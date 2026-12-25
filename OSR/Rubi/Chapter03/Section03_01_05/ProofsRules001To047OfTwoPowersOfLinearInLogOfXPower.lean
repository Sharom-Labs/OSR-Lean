module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.Rubi.Chapter03.Section03.Lemmas
public import OSR.Rubi.Chapter03.Section03_01_05.StatedRules001To051
public import OSR.Toolkit.LogarithmProducts
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.Decide
import OSR.IntegrationFindings
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.Syntax
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_one _root_.OSR.Toolkit.intValue_neg_one_add_intCast _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_intCast
open OSR.SymbolicDerivative OSR.Toolkit OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "ruleSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| ruleSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "basicGuard" : tactic =>
  `(tactic| (repeat' apply And.intro) <;>
    first | assumption | omega | positivity | tauto | linarith | grind | skip)

/-- `rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerate`, stated through its shared definition. -/
def rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerate : CalculusRule := rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCopy

set_option maxHeartbeats 1000000 in
theorem rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerate_holds_real_integer_exponents : rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.Holds .real := by
  show rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCopy.Holds .real
  apply substitutionHolds_of_chain_rule_pointwise DerivativeLaws.real rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCopy.body
    (rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCopy.integrals[0]!).2 (rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCopy.substs[0]!).2
    (leftFactorOrOne rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCopy.result) (by decide) (by decide)
  intro env hcs t hF
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    ruleSimp [rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCopy, Defined, eval, FieldInterpretation.real, hn] at hh
  have en := (intValue?_eq_some_iff _ _).1 hn
  rcases hp : intValue? (env "p") with _ | kp
  · have hh := hF.self_of_nhds
    ruleSimp [rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCopy, Defined, eval, FieldInterpretation.real, hp] at hh
  have ep := (intValue?_eq_some_iff _ _).1 hp
  rcases hq : intValue? (env "q") with _ | kq
  · have hh := hF.self_of_nhds
    ruleSimp [rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCopy, Defined, eval, FieldInterpretation.real, hq] at hh
  have eq := (intValue?_eq_some_iff _ _).1 hq
  have hn0 := hcs _ List.mem_cons_self
  ruleSimp [rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCopy, Condition.Holds, Defined, eval, FieldInterpretation.real, en, ep, eq] at hn0
  have hpoint := hF.self_of_nhds
  ruleSimp [rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCopy, leftFactorOrOne, Defined, eval, IsDifferentiable, derivativeExpr,
    Expr.varList, FieldInterpretation.real, DerivativeLaws.real, en, ep, eq] at hpoint
  have ht : t ≠ 0 := by grind
  have hpos : 0 < env "c" * t ^ kn := by grind
  have hc : env "c" ≠ 0 := by
    intro hz
    simp [hz] at hpos
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals ruleSimp [rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCopy, leftFactorOrOne, Defined, eval, IsDifferentiable, derivativeExpr,
    Expr.varList, FieldInterpretation.real, DerivativeLaws.real, en, ep, eq]
  case refine_6 =>
    rw [zpow_eq_zpow_pred_mul_self (x := t) (k := kn) (fun _ => ht)]
    field_simp [hc, ht]
  all_goals basicGuard

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

noncomputable def rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReduction.sharedSampleAssignment (s : String) : ℂ :=
  if s = "c" then -1 else if s = "n" then 1 else 0

def Section03_01_05.identityAntiderivative (_ : String) (z : ℂ) : ℂ := z

/-- counterexample: With c = −1, n = 1 and p = q = 0, the original complex substitution log(−x) is discontinuous at x = 1. Substitute c·x^n and put the logarithm and its reciprocal Jacobian in the residual. The original real statement already holds. -/
theorem rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerate_not_holds_complex_integer_exponents : ¬ rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.Holds .complex := by
  show ¬ rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCopy.Holds .complex
  show ¬ SubstitutionHolds FieldInterpretation.complex "x" rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCopy.conditions
    rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCopy.body rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCopy.result rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCopy.integrals rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCopy.substs
  have i0 : intValue? (0 : ℂ) = some 0 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i1 : intValue? (1 : ℂ) = some 1 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  intro rule
  have guards : ∀ g ∈ rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCopy.conditions, g.Holds FieldInterpretation.complex rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReduction.sharedSampleAssignment := by
    norm_num [rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCopy, Condition.Holds, Defined, eval, FieldInterpretation.complex, rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReduction.sharedSampleAssignment, i0, i1, im1]
  have nonzero : ∀ᶠ w in 𝓝 (1 : ℂ), w ≠ 0 := isOpen_ne.mem_nhds (by norm_num)
  have hdom : ∀ᶠ w in 𝓝 (1 : ℂ),
      Defined FieldInterpretation.complex (Function.update rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReduction.sharedSampleAssignment "x" w) rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCopy.body := by
    filter_upwards [nonzero] with w hw
    norm_num [rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCopy, Defined, eval, FieldInterpretation.complex, rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReduction.sharedSampleAssignment, i0, i1, im1, hw]
  have hphi : ∀ i ∈ rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCopy.integrals,
      HasDerivAt (Section03_01_05.identityAntiderivative i.1)
        (eval FieldInterpretation.complex (Function.update rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReduction.sharedSampleAssignment "x"
          (substitutedValueAt FieldInterpretation.complex rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReduction.sharedSampleAssignment rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCopy.substs "x" i.1 (1 : ℂ))) i.2)
        (substitutedValueAt FieldInterpretation.complex rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReduction.sharedSampleAssignment rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCopy.substs "x" i.1 (1 : ℂ)) := by
    intro i hi
    simp only [rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCopy, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    change HasDerivAt id _ _
    convert hasDerivAt_id (Complex.log (-1)) using 1 <;>
      simp [rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCopy, eval, substitutedValueAt, FieldInterpretation.complex, rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReduction.sharedSampleAssignment, i0, i1]
  have hc := ((rule rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReduction.sharedSampleAssignment guards (1 : ℂ) hdom).2 Section03_01_05.identityAntiderivative hphi).2.continuousAt
  have hcneg : ContinuousAt (fun w : ℂ => Complex.log (-w)) 1 := by
    simpa [rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCopy, Section03_01_05.identityAntiderivative, eval, assignmentWithSubstitutedIntegralValues, substitutedValueAt, FieldInterpretation.complex, rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReduction.sharedSampleAssignment, i0, i1, im1] using hc
  have hclog : ContinuousAt Complex.log (-1 : ℂ) := by
    have hneg : ContinuousAt (fun z : ℂ => -z) (-1) := continuousAt_neg
    have hnegT : Tendsto (fun z : ℂ => -z) (𝓝 (-1)) (𝓝 (1 : ℂ)) := by
      simpa using hneg.tendsto
    change Tendsto Complex.log (𝓝 (-1)) (𝓝 (Complex.log (-1)))
    have hcomp := hcneg.tendsto.comp hnegT
    simpa [Function.comp_def] using hcomp
  exact CalculusAudit.not_continuousAt_log_of_neg_real (by norm_num) (by norm_num) hclog

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open OSR.Toolkit
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

/-- Not the exported rule: an adjusted form of `rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerate` used for other variants. -/
def rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCorrectedTemplate : CalculusRule := { rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCopy with
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.var "x")))) (.var "q"))) (.pow (.var "x") (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))] }

theorem Section03_01_05.logarithm_substitution_holds_after_expansion {K : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
    (I : FieldInterpretation K) (nzLog : ∀ z, I.lnDefined z → z≠0) :
    SubstitutionHolds I "x" rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCorrectedTemplate.conditions rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCorrectedTemplate.body rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCorrectedTemplate.result
      rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCorrectedTemplate.integrals rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCorrectedTemplate.substs := by
  apply substitution_holds_with_constant_factor rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCorrectedTemplate.body (rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCorrectedTemplate.integrals[0]!).2 (rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCorrectedTemplate.substs[0]!).2
    (leftFactorOrSelf rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCorrectedTemplate.result) (by decide) (by decide)
  intro env hc t hF
  have im : I.toInt? (-1:K) = some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
  have gn := hc _ (show rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCorrectedTemplate.conditions[0]! ∈ rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCorrectedTemplate.conditions by simp [rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCorrectedTemplate,rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCopy])
  rnorm [rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCorrectedTemplate,rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCopy,Condition.Holds,Defined,eval] at gn
  rcases hn : I.toInt? (env "n") with _ | kn
  · have H := hF.self_of_nhds
    rnorm [rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCorrectedTemplate,rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCopy,Defined,eval,hn] at H
  rcases hp : I.toInt? (env "p") with _ | kp
  · have H := hF.self_of_nhds
    rnorm [rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCorrectedTemplate,rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCopy,Defined,eval,hp] at H
  rcases hq : I.toInt? (env "q") with _ | kq
  · have H := hF.self_of_nhds
    rnorm [rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCorrectedTemplate,rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCopy,Defined,eval,hq] at H
  have en := (I.toInt?_eq _ _).1 hn
  let u (w : K) := env "c"*w^kn
  have ht := hF.self_of_nhds
  rnorm [rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCorrectedTemplate,rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCopy,leftFactorOrSelf,Defined,eval,im,hn,hp,hq] at ht hF ⊢
  have t0 : t≠0 := by tauto
  have logok : I.lnDefined (u t) := by tauto
  have c0 : env "c"≠0 := left_ne_zero_of_mul (nzLog _ logok)
  have du := (hasStrictDerivAt_zpow kn t (Or.inl t0)).const_mul (env "c")
  have slope : env "c"*((kn:K)*t^(kn-1))≠0 := by rw [←en]; exact mul_ne_zero c0 (mul_ne_zero gn (zpow_ne_zero _ t0))
  have onto : Filter.map u (𝓝 t) = 𝓝 (u t) := du.map_nhds_eq slope
  have transfer {P : K → Prop} (h : ∀ᶠ w in 𝓝 t, P (u w)) : ∀ᶠ v in 𝓝 (u t), P v := by
    rw [←onto]
    exact h
  have l : ∀ᶠ v in 𝓝 (u t), I.lnDefined v := transfer hF.1.1.1.2
  have nr : ∀ᶠ v in 𝓝 (u t), v≠0 := l.mono (fun v hv => nzLog v hv)
  refine ⟨gn, fun _ => hF.2, ⟨⟨⟨l,fun h => transfer (hF.1.1.2 h)⟩,⟨l,fun h => transfer (hF.1.2.2 h)⟩⟩,nr⟩, _, du.hasDerivAt, ?_⟩
  generalize (env "a"+env "b"*I.ln (env "c"*t^kn))^kp = A
  generalize (env "d"+env "e"*I.ln (env "c"*t^kn))^kq = B
  have pred : t^(kn-1)*t=t^kn := by simpa using (zpow_add_one₀ t0 (kn-1)).symm
  rw [←en]
  field_simp [gn,t0,c0,zpow_ne_zero kn t0]
  linear_combination -A*B*pred

theorem rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCorrectedTemplate_holds_real_integer_exponents : rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCorrectedTemplate.Holds .real := Section03_01_05.logarithm_substitution_holds_after_expansion FieldInterpretation.real (fun _ h => ne_of_gt h)

theorem rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCorrectedTemplate_holds_complex_integer_exponents : rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCorrectedTemplate.Holds .complex := Section03_01_05.logarithm_substitution_holds_after_expansion FieldInterpretation.complex (fun _ h => h)

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReduction with non-degeneracy conditions (numerically checked) -/
def rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "B") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.int 2))) (.pow (.app2 .mul (.var "b") (.var "e")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "A")) (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.var "b") (.var "n"))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "A", "B", "n"]
  conditions := [.ne (.app2 .mul (.var "b") (.var "e")) (.int 0)]
  priority := 9518
  description := "RUBI 3.1.5 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:1" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#1"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
local macro "trigLeaf" : tactic =>
  `(tactic| first | assumption | omega | (right; omega) | (left; assumption) | (intro h; exfalso; omega) | (intro h; apply_assumption <;> omega) | (left; solve_by_elim (maxDepth := 3) [And.intro]) | (intro h; solve_by_elim (maxDepth := 3) [And.intro]))
local macro "trigDomain" : tactic =>
  `(tactic| ((repeat' apply And.intro) <;> trigLeaf))
local macro "castExponent" : tactic =>
  `(tactic| first | ring1 | (push_cast; ring1))
local macro "negativeDomain" h:term : tactic =>
  `(tactic| first | assumption | (exfalso; omega) | (apply $h; omega))
local macro "nextPower" h:term : tactic =>
  `(tactic| first | (left; assumption) | (right; omega) | (exact ($h).elim Or.inl (by intro hk; right; omega)))
local macro "trigObligation" "(" t:tactic ")" : tactic =>
  `(tactic| ($t <;> trigDomain))

set_option maxHeartbeats 1600000 in
theorem rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate_holds_real_integer_exponents : rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate.conditions rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate.body rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate.result rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate.integrals
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real _ (leftSummandOrSelfOfSum rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate.result) (rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate.integrals[0]!.2) (leftFactorOfLastSummandOrOne rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hc t hF
  rcases hn : FieldInterpretation.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate, Defined, eval, hn] at h
  have en := (FieldInterpretation.real.toInt?_eq _ _).mp hn
  have intN3 : FieldInterpretation.real.toInt? (-3:ℝ) = some (-3) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have intN2 : FieldInterpretation.real.toInt? (-2:ℝ) = some (-2) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have intN1 : FieldInterpretation.real.toInt? (-1:ℝ) = some (-1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int0 : FieldInterpretation.real.toInt? (0:ℝ) = some (0) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int1 : FieldInterpretation.real.toInt? (1:ℝ) = some (1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int2 : FieldInterpretation.real.toInt? (2:ℝ) = some (2) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int3 : FieldInterpretation.real.toInt? (3:ℝ) = some (3) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int4 : FieldInterpretation.real.toInt? (4:ℝ) = some (4) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have u0 : FieldInterpretation.real.toInt? ((env "n" + (-1))) = some (n - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have g0 := hc (.ne (.app2 .mul (.var "b") (.var "e")) (.int 0)) (by simp [rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0] at g0
  have hd := hF.self_of_nhds
  trigSimp [rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0] at hd
  have hlog : 0 < ((env "c" * (((env "d" + (env "e" * t))) ^ (n)))) := by
    change FieldInterpretation.real.lnDefined _; clear * - hd; tauto
  have hnzlog : ((env "c" * (((env "d" + (env "e" * t))) ^ (n)))) ≠ 0 := ne_of_gt hlog
  have hoklog : DerivativeLaws.real.lnOk ((env "c" * (((env "d" + (env "e" * t))) ^ (n)))) := hlog
  have logLeft := (mul_ne_zero_iff.mp hnzlog).1
  have logRight := (mul_ne_zero_iff.mp hnzlog).2
  have hroot : FieldInterpretation.real.root ((env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * (((env "d" + (env "e" * t))) ^ (n))))))) ((2)) ≠ 0 := by clear * - hd; tauto
  have hrad : 0 < (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * (((env "d" + (env "e" * t))) ^ (n)))))) := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) hroot.symm)
  have hrootok : DerivativeLaws.real.rootOk ((env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * (((env "d" + (env "e" * t))) ^ (n))))))) := hrad
  have hrad0 := hrad.le
  have hsquare : (FieldInterpretation.real.root ((env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * (((env "d" + (env "e" * t))) ^ (n))))))) ((2)))^2 = (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * (((env "d" + (env "e" * t))) ^ (n)))))) := Real.sq_sqrt hrad.le
  have src0 : n<0 → ((env "d" + (env "e" * t))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd0S4 : n<0 → ((env "d" + (env "e" * t)))≠0 := by
    intro h
    negativeDomain src0
  have od0S4 : ((env "d" + (env "e" * t)))≠0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (nd0S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd0S4 od0S4
  have sinhDef (x : ℝ) : FieldInterpretation.real.fnDefined .sinh x := trivial
  have coshDef (x : ℝ) : FieldInterpretation.real.fnDefined .cosh x := trivial
  clear hc hF
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, sinhDef, coshDef])
  · trigSimp [rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, sinhDef, coshDef, derivativeExpr]
    have wn := cast_succ_mul_zpow_succ ((env "d"+env "e"*t)) (n-1)
    rw [show n-1+1=n by omega, ← en] at wn
    generalize (FieldInterpretation.real.root ((env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * (((env "d" + (env "e" * t))) ^ (n))))))) ((2))) = S at hroot hsquare ⊢
    generalize (env "d"+env "e"*t)^(n-1) = N0 at wn ⊢
    generalize (env "d"+env "e"*t)^n = N at hnzlog logRight wn hsquare ⊢
    field_simp
    grobner

end

section
open OSR.Calculus OSR.Toolkit

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansion with NeQ[d, 0] (numerically checked) -/
def rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate : CalculusRule where
  id := "integration.rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")) (.pow (.app2 .mul (.var "x") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")) (.pow (.var "x") (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 9030
  description := "rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansion with NeQ[d, 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:13" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#13"

/-- rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReduction with NeQ[Multiply[g, Add[m, 1]], 0]; NeQ[Add[m, 1], 0] (numerically checked) -/
def rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:28"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "r")))))) (.var "q")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "r")))))) (.var "q"))) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "q")) (.var "r")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "p")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "r")))))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "r")))))) (.var "q"))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "n", "r", "p", "q"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "q"),
    .gt (.var "q") (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.var "g") (.app2 .add (.var "m") (.int 1))) (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)]
  priority := 9077
  description := "rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReduction with NeQ[Multiply[g, Add[m, 1]], 0]; NeQ[Add[m, 1], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:28" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#28"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReduction with NeQ[Multiply[b, n, Add[p, 1]], 0]; NeQ[r, 0] -/
def rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate : CalculusRule where
  id := "integration.rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:33"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "m")) (.var "r")) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.int (-1))))]
  independent := ["a", "b", "c", "d", "e", "f", "r", "m", "n", "p"]
  conditions := [.int (.var "p"), .gt (.var "p") (.int 0), .ne (.app2 .mul (.var "d") (.var "e")) (.int 1),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0),
    .ne (.var "r") (.int 0)]
  priority := 9293
  description := "rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReduction with NeQ[Multiply[b, n, Add[p, 1]], 0]; NeQ[r, 0]"
  provenance := Section03.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:33" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#33"

theorem rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate_holds_real_integer_exponents : rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate.conditions rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate.body rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate.result rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hi2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ord : ∀ (x y : ℤ), FieldInterpretation.real.lt (x : ℝ) (y : ℝ) → x < y := by
    intro x y h
    have h' : FieldInterpretation.real.lt ((x : ℚ) : ℝ) ((y : ℚ) : ℝ) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (FieldInterpretation.real_lt_ratCast_iff _ _).1 h'
  have hA0 := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hA0
  have hr0 : env "r" ≠ 0 := by have h := hc (.ne (.var "r") (.int 0)) (by simp [rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate]); simpa [Condition.Holds, Defined, eval] using h
  rcases hk_r : intValue? (env "r") with _ | kr
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_r, -Real.log_eq_zero] at h
  have h_r : env "r" = (kr : ℝ) := (intValue?_eq_some_iff _ _).1 hk_r
  rcases hk_m : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_r, hk_m, -Real.log_eq_zero] at h
  have h_m : env "m" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hk_m
  rcases hk_n : intValue? (env "n") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_r, hk_m, hk_n, -Real.log_eq_zero] at h
  have h_n : env "n" = (i : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_r, hk_m, hk_n, hk_p, -Real.log_eq_zero] at h
  have h_p : env "p" = (kp : ℝ) := (intValue?_eq_some_iff _ _).1 hk_p
  have g_p := hc (.gt (.var "p") (.int 0)) (by simp [rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate])
  have hkp : 0 < kp := by
    simp only [Condition.Holds, Defined, eval, true_and] at g_p; simp only [h_p] at g_p; exact ord _ _ (by simpa using g_p)
  have ep1 : intValue? (env "p" + 1) = some (kp + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_p]; push_cast; ring)
  have ej1 : intValue? (env "m" + -1 * 1) = some (j - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  have ej1' : intValue? (env "m" + -1) = some (j - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  have hp0 : ¬ kp < 0 := by omega
  have hp1 : ¬ kp + 1 < 0 := by omega
  have hkr0 : kr ≠ 0 := by intro h; apply hr0; rw [h_r, h]; simp
  have hEne : ∀ w : ℝ, 0 < env "d" * (env "e" + env "f" * w ^ j) ^ kr → (env "e" + env "f" * w ^ j) ≠ 0 := by
    intro w h h0; rw [h0, zero_zpow kr hkr0, mul_zero] at h; exact lt_irrefl 0 h
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate.body →
      0 < env "d" * (env "e" + env "f" * w ^ j) ^ kr ∧ 0 < env "c" * w ^ i ∧ w ≠ 0 ∧ (j < 0 → w ≠ 0) := by
    intro w h
    simp [rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate, Defined, eval, FieldInterpretation.real, hk_m, hk_n, hk_p, hk_r, ep1, ej1, ej1', hm1, hi2, -Real.log_eq_zero, hp0] at h
    first | tauto | (trace_state; sorry)
  refine ⟨fun i' hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3, h4⟩ := hBody w hw
    simp [Defined, eval, FieldInterpretation.real, hk_m, hk_n, hk_p, hk_r, ep1, ej1, ej1', hm1, hi2, -Real.log_eq_zero, hp1, h2, h3, hEne w h1]
    first | done | exact ⟨fun _ => h3, fun _ => h3⟩ | exact fun _ => h3 | exact fun _ => hEne w h1 | exact ⟨fun _ => h3, fun _ => hEne w h1⟩ | exact ⟨h4, fun _ => hEne w h1⟩ | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3, h4⟩ := hBody w hw
    simp [rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hk_m, hk_n, hk_p, hk_r, ep1, ej1, ej1', hm1, hi2, -Real.log_eq_zero, hp1, h1, h2, h3, hA0]
    first | done | exact ⟨h4, fun _ => h3⟩ | exact h4 | exact fun _ => hEne w h1 | exact ⟨fun _ => hEne w h1, h4⟩ | exact ⟨h4, fun _ => hEne w h1⟩ | exact ⟨⟨h4, fun _ => hEne w h1⟩, fun _ => h3⟩ | (trace_state; sorry)
  · simp only [rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hp1', hp2', ht0, -⟩ := hBody t hF.self_of_nhds
    have hE0 := hEne t hp1'
    have hΦ' : HasDerivAt (Φ "I1") (t ^ (j - 1) * (env "a" + env "b" * Real.log (env "c" * t ^ i)) ^ (kp + 1) * (env "e" + env "f" * t ^ j)⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hk_m, hk_n, hk_p, hk_r, ep1, ej1, ej1', hm1, hi2, -Real.log_eq_zero]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate.body = Real.log (env "d" * (env "e" + env "f" * t ^ j) ^ kr) * (env "a" + env "b" * Real.log (env "c" * t ^ i)) ^ kp * t⁻¹ := by
      simp [rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate, eval, FieldInterpretation.real, hk_m, hk_n, hk_p, hk_r, ep1, ej1, ej1', hm1, hi2, -Real.log_eq_zero]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate.result) =
        fun w => Real.log (env "d" * (env "e" + env "f" * w ^ j) ^ kr) * (env "a" + env "b" * Real.log (env "c" * w ^ i)) ^ (kp + 1) * (env "b" * env "n" * (env "p" + 1))⁻¹ + -1 * env "f" * env "m" * env "r" * (env "b" * env "n" * (env "p" + 1))⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hk_m, hk_n, hk_p, hk_r, ep1, ej1, ej1', hm1, hi2, -Real.log_eq_zero, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hEd : HasDerivAt (fun w => (env "e" + env "f" * w ^ j)) (env "f" * ((j : ℝ) * t ^ (j - 1))) t :=
      ((hasDerivAt_zpow j t (Or.inl ht0)).const_mul _).const_add _
    have hL1 := (Toolkit.hasDerivAt_log_monomial (env "d") (env "e" + env "f" * t ^ j) kr hp1').comp t hEd
    have hL2 := ((Toolkit.hasDerivAt_log_monomial (env "c") t i hp2').const_mul (env "b")).const_add (env "a")
    have hL2p := HasDerivAt.comp t (hasDerivAt_zpow (kp + 1) _ (Or.inr (by omega))) hL2
    refine (((hL1.mul hL2p).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    rw [zpow_sub_one₀ ht0]
    all_goals first
      | (rw [show (env "a" + env "b" * Real.log (env "c" * t ^ i)) ^ (kp + 1) = (env "a" + env "b" * Real.log (env "c" * t ^ i)) ^ kp * (env "a" + env "b" * Real.log (env "c" * t ^ i)) by rw [Toolkit.real_zpow_succ_of _ _ (Or.inr (by omega))]]
         generalize (env "a" + env "b" * Real.log (env "c" * t ^ i)) ^ kp = Lk
         generalize (env "a" + env "b" * Real.log (env "c" * t ^ i)) = L2
         generalize Real.log (env "d" * (env "e" + env "f" * t ^ j) ^ kr) = L1
         simp only [div_eq_mul_inv]
         generalize hEe : (env "e" + env "f" * t ^ j) = E at hE0 ⊢
         simp only [h_m, h_n, h_p, h_r] at *
         try casesm* _ ∧ _
         field_simp
         push_cast
         ring)
      | (trace_state; sorry)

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

/-- complex: counterexample at the branch cut of the principal logarithm: at a = e = 0 and b = c = n = p = d = f = r = q = 1 the integrand log x is defined near x = -1, but the result x log x - Φ(x) jumps across the cut (Lean theorem logPowLogPow_counterexample_complex). -/
theorem rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction_not_holds_complex_integer_exponents : ¬ rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction.Holds .complex := by
  show ¬ ReductionHolds FieldInterpretation.complex "x" rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction.conditions rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction.body rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction.result
    rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction.integrals
  obtain ⟨Φ, hΦd⟩ : ∃ Φ : String → ℂ → ℂ, Φ = fun h w =>
      w * (((rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction.integrals.lookup h).map
        (eval FieldInterpretation.complex (Function.update (fun s => if s = "b" ∨ s = "c" ∨ s = "n" ∨ s = "p" ∨ s = "d" ∨ s = "f" ∨ s = "r" ∨ s = "q" then 1 else 0 : String → ℂ) "x" (-1)))).getD 0) := ⟨_, rfl⟩
  refine Toolkit.not_reductionHolds_of_result_not_continuousAt (fun s => if s = "b" ∨ s = "c" ∨ s = "n" ∨ s = "p" ∨ s = "d" ∨ s = "f" ∨ s = "r" ∨ s = "q" then 1 else 0 : String → ℂ) (-1) ?_ ?_ Φ ?_ ?_
  · norm_num [rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction, Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one]
  · filter_upwards [eventually_ne_nhds (by norm_num : (-1 : ℂ) ≠ 0)] with v hv
    simp [rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one, hv]
  · simp only [rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [hΦd, List.lookup]; exact hasDerivAt_mul_const _)
  · have hfun : (fun v => eval FieldInterpretation.complex (assignmentWithIntegralValues (fun s => if s = "b" ∨ s = "c" ∨ s = "n" ∨ s = "p" ∨ s = "d" ∨ s = "f" ∨ s = "r" ∨ s = "q" then 1 else 0 : String → ℂ)
        (rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction.integrals.map (·.1)) Φ "x" v) rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction.result) = fun w => (fun w l => w * l) w (Complex.log w) + (fun w => -Φ "I2" w) w := by
      funext w
      simp [rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one, Toolkit.intValue_complex_two_add_neg_one]
      try ring
    rw [hfun]
    exact Toolkit.not_continuousAt_comp_log_add_of_jump (fun w l => w * l) (by fun_prop) (by intro h; have := congrArg Complex.im h; simp at this; linarith [Real.pi_pos])
      (fun w => -Φ "I2" w) (by simp only [hΦd]; fun_prop)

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
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **3.1.5 #13** with `d ≠ 0`: `1/x - e/(d + e x) = d/(x (d + e x))`.** -/
theorem rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate.conditions rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate.body rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate.result rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate.integrals := by
  intro env hc t hF
  have hd0 : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hk_p : I.toInt? (env "p") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate, Defined, eval, hk_p] at h
  have h_p : env "p" = (i : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate, Defined, eval, hk_p, hk_n] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have h0 := hF.self_of_nhds
  simp [rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate, Defined, eval, hk_p, hk_n, Toolkit.toInt_neg_one] at h0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    all_goals
      filter_upwards [hF] with w hw
      simp [rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate, Defined, eval, hk_p, hk_n, Toolkit.toInt_neg_one] at hw
      simp [Defined, eval, hk_p, hk_n, Toolkit.toInt_neg_one]
      first
        | done
        | exact hw.1
        | exact ⟨⟨fun h => hw.1.1 (by omega), hw.1.2⟩, hw.2⟩
        | exact ⟨hw.1, hw.2.1⟩
        | exact ⟨hw.1, hw.2.2⟩
        | exact ⟨⟨fun h => by
            by_cases hm : mm < 0
            · exact hw.1.1 hm
            · exact hw.2.1 (by omega), hw.1.2⟩, hw.2⟩
        | exact ⟨⟨⟨hw.1.1.1, fun h => hw.1.1.2 (by omega)⟩, hw.1.2⟩, hw.2⟩
        | exact ⟨⟨fun _ => hw.2, hw.1.1.1, hw.1.1.2⟩, hw.1.2⟩
  · exact Eventually.of_forall fun w => by simp [rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, hd0]
  · simp only [rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") (((env "a" + (env "b" * I.ln (env "c" * t ^ j))) ^ i * (t)⁻¹)) t := by
      convert hΦ1 using 1
      simp [eval, hk_p, hk_n, Toolkit.toInt_neg_one]
    have hΦ2' : HasDerivAt (Φ "I2") (((env "a" + (env "b" * I.ln (env "c" * t ^ j))) ^ i * (env "d" + (env "e" * t))⁻¹)) t := by
      convert hΦ2 using 1
      simp [eval, hk_p, hk_n, Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate.body = ((env "a" + (env "b" * I.ln (env "c" * t ^ j))) ^ i * (t * (env "d" + (env "e" * t)))⁻¹) := by
      simp [rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate, eval, hk_p, hk_n, Toolkit.toInt_neg_one]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate.result) =
        fun w => (((1 * (env "d")⁻¹) * Φ "I1" w) + ((((-1) * env "e") * (env "d")⁻¹) * Φ "I2" w)) := by
      funext w
      simp [rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one]
      try first | ring1 | simp
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    rw [mul_inv]
    have hx : t * t⁻¹ = 1 := mul_inv_cancel₀ (by simp_all)
    have hD : (env "d" + (env "e" * t)) * (env "d" + (env "e" * t))⁻¹ = 1 := mul_inv_cancel₀ (by simp_all)
    have hd : env "d" * (env "d")⁻¹ = 1 := mul_inv_cancel₀ hd0
    generalize (env "a" + (env "b" * I.ln (env "c" * t ^ j))) ^ i = Lp
    generalize t⁻¹ = xi at hx ⊢
    generalize (env "d" + (env "e" * t))⁻¹ = Di at hD ⊢
    generalize (env "d")⁻¹ = di at hd ⊢
    linear_combination (Lp * xi * Di) * hd + (Lp * env "e" * di * Di) * hx - (Lp * di * xi) * hD

theorem rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate_holds_real_integer_exponents : rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate.Holds .real :=
  rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate_holds_complex_integer_exponents : rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate.Holds .complex :=
  rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- Integration by parts for a product of two powers of logarithms, over ℝ. -/
theorem rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction_holds_real_integer_exponents : rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction.conditions rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction.body
    rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction.result rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction.integrals
  intro env hc t hF
  have hgp := hc (.gt (.var "p") (.int 0)) (by simp [rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction])
  have hgq := hc (.gt (.var "q") (.int 0)) (by simp [rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction])
  have hip := hc (.int (.var "p")) (by simp [rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction])
  have hiq := hc (.int (.var "q")) (by simp [rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction])
  obtain ⟨-, p, hkp⟩ := hip
  obtain ⟨-, q, hkq⟩ := hiq
  simp only [Condition.Holds, Defined, eval, FieldInterpretation.real, true_and] at hgp hgq hkp hkq
  have hp : 0 < p := by rw [Toolkit.eq_intCast_of_intValue_eq_some hkp] at hgp; exact_mod_cast hgp
  have hq : 0 < q := by rw [Toolkit.eq_intCast_of_intValue_eq_some hkq] at hgq; exact_mod_cast hgq
  rcases hkn : intValue? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction, Defined, eval, FieldInterpretation.real, hkn] at h
  rcases hkr : intValue? (env "r") with _ | r
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction, Defined, eval, FieldInterpretation.real, hkr] at h
  have hp1 : intValue? (env "p" + -1) = some (p - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [Toolkit.eq_intCast_of_intValue_eq_some hkp]; push_cast; ring)
  have hq1 : intValue? (env "q" + -1) = some (q - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [Toolkit.eq_intCast_of_intValue_eq_some hkq]; push_cast; ring)
  have hp1n : ¬ p - 1 < 0 := by omega
  have hq1n : ¬ q - 1 < 0 := by omega
  have hpn : ¬ p < 0 := by omega
  have hqn : ¬ q < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction.body →
      (n < 0 → w ≠ 0) ∧ 0 < env "c" * w ^ n ∧ (r < 0 → w ≠ 0) ∧ 0 < env "f" * w ^ r := by
    intro w h
    simp [rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction, Defined, eval, FieldInterpretation.real, hkn, hkr, hkp, hkq, hpn, hqn] at h
    exact ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      obtain ⟨h1, h2, h3, h4⟩ := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkn, hkr, hkp, hkq, hp1, hq1, hpn, hqn, hp1n, hq1n]
      exact ⟨⟨h1, h2⟩, h3, h4⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3, h4⟩ := hD w hw
    simp [rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkn, hkr, hkp, hkq, hpn, hqn]
    exact ⟨⟨h1, h2⟩, h3, h4⟩
  · simp only [rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    obtain ⟨-, hc0, -, hf0⟩ := hD t hF.self_of_nhds
    set L1 : ℝ → ℝ := fun w => env "a" + env "b" * Real.log (env "c" * w ^ n) with hL1
    set L2 : ℝ → ℝ := fun w => env "d" + env "e" * Real.log (env "f" * w ^ r) with hL2
    have hd1 : HasDerivAt L1 (env "b" * ((n : ℝ) / t)) t :=
      ((Toolkit.hasDerivAt_log_monomial _ t n hc0).const_mul _).const_add _
    have hd2 : HasDerivAt L2 (env "e" * ((r : ℝ) / t)) t :=
      ((Toolkit.hasDerivAt_log_monomial _ t r hf0).const_mul _).const_add _
    have hP : HasDerivAt (fun w => L1 w ^ p) ((p : ℝ) * L1 t ^ (p - 1) * (env "b" * ((n : ℝ) / t))) t :=
      (hasDerivAt_zpow p (L1 t) (Or.inr hp.le)).comp t hd1
    have hQ : HasDerivAt (fun w => L2 w ^ q) ((q : ℝ) * L2 t ^ (q - 1) * (env "e" * ((r : ℝ) / t))) t :=
      (hasDerivAt_zpow q (L2 t) (Or.inr hq.le)).comp t hd2
    have key := ((((hasDerivAt_id t).mul hP).mul hQ).add (hΦ1.const_mul
      (-1 * env "e" * env "q" * env "r"))).add (hΦ2.const_mul (-1 * env "b" * env "n" * env "p"))
    convert key using 1
    · funext w
      simp [rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkn, hkr, hkp, hkq, hL1, hL2]
    · simp [rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction, eval, FieldInterpretation.real, hkn, hkr, hkp, hkq, hp1, hq1, hL1, hL2]
      have e1 := Toolkit.mul_intCast_div_self_of_monomial_pos _ t n hc0
      have e2 := Toolkit.mul_intCast_div_self_of_monomial_pos _ t r hf0
      rw [Toolkit.eq_intCast_of_intValue_eq_some hkn, Toolkit.eq_intCast_of_intValue_eq_some hkr, Toolkit.eq_intCast_of_intValue_eq_some hkp, Toolkit.eq_intCast_of_intValue_eq_some hkq]
      generalize env "a" + env "b" * Real.log (env "c" * t ^ n) = A
      generalize env "d" + env "e" * Real.log (env "f" * t ^ r) = B
      linear_combination (-(p : ℝ) * env "b" * A ^ (p - 1) * B ^ q) * e1 +
        (-(q : ℝ) * env "e" * A ^ p * B ^ (q - 1)) * e2

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **3.1.5 #28** with `g (m + 1) ≠ 0`, `p > 0` and `q > 0`, over ℝ: integration by parts, from
`x (n/x) = n` and `x (r/x) = r`. -/
theorem rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate_holds_real_integer_exponents : rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate.conditions rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate.body
    rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate.result rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hW1 : env "g" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "g") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW2 : env "m" + 1 ≠ 0 := by
    have h := hc (.ne (.app2 .add (.var "m") (.int 1)) (.int 0)) (by simp [rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hgp := hc (.gt (.var "p") (.int 0)) (by simp [rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate])
  have hgq := hc (.gt (.var "q") (.int 0)) (by simp [rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate])
  rcases hkm : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkp : intValue? (env "p") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp] at h
  rcases hkq : intValue? (env "q") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp, hkq] at h
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp, hkq, hkn] at h
  rcases hkr : intValue? (env "r") with _ | rr
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp, hkq, hkn, hkr] at h
  have h_m : env "m" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have h_p : env "p" = (i : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have h_q : env "q" = (l : ℝ) := (intValue?_eq_some_iff _ _).1 hkq
  have h_n : env "n" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have h_r : env "r" = (rr : ℝ) := (intValue?_eq_some_iff _ _).1 hkr
  have hi : 0 < i := by
    simp only [Condition.Holds, Defined, eval, FieldInterpretation.real, true_and] at hgp
    rw [h_p] at hgp; exact_mod_cast hgp
  have hl : 0 < l := by
    simp only [Condition.Holds, Defined, eval, FieldInterpretation.real, true_and] at hgq
    rw [h_q] at hgq; exact_mod_cast hgq
  have e1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  have e2 : intValue? (env "p" + -1 * 1) = some (i - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_p]; push_cast; ring)
  have e2' : intValue? (env "p" + -1) = some (i - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_p]; push_cast; ring)
  have e3 : intValue? (env "q" + -1 * 1) = some (l - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_q]; push_cast; ring)
  have e3' : intValue? (env "q" + -1) = some (l - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_q]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate.body →
      ((k < 0 → ¬env "g" = 0 ∧ ¬w = 0) ∧
        ((j < 0 → ¬w = 0) ∧ 0 < env "c" * w ^ j) ∧ (i < 0 → ¬(env "a" + env "b" * Real.log (env "c" * w ^ j)) = 0)) ∧
      ((rr < 0 → ¬w = 0) ∧ 0 < env "f" * w ^ rr) ∧ (l < 0 → ¬(env "d" + env "e" * Real.log (env "f" * w ^ rr)) = 0) := by
    intro w h
    simpa [rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp, hkq, hkn, hkr] using h
  have hW1' := hW1
  simp only [ne_eq, mul_eq_zero, not_or] at hW1'
  refine ⟨fun i' hi' => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi'
    rcases hi' with rfl | rfl
    all_goals
      filter_upwards [hF] with w hw
      obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, hkp, hkq, hkn, hkr, e2, e2', e3, e3']
      first
        | exact ⟨⟨h1, h2, h3⟩, h4, fun h => absurd h (by omega)⟩
        | exact ⟨⟨h1, h2, fun h => absurd h (by omega)⟩, h4, h5⟩
        | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hD w hw
    simp [rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkp, hkq, hkn, hkr, e1, hm1]
    first
      | exact ⟨⟨⟨fun h => h1 (by omega), h2, h3⟩, h4, h5⟩, hW1'⟩
      | exact ⟨⟨⟨⟨fun h => h1 (by omega), h2, h3⟩, h4, h5⟩, hW1'⟩, hW2⟩
      | (trace_state; sorry)
  · simp only [rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    obtain ⟨⟨hk0, ⟨-, hc0⟩, -⟩, ⟨-, hf0⟩, -⟩ := hD t hF.self_of_nhds
    have hΦ1' : HasDerivAt (Φ "I1") ((env "g" * t) ^ k * (env "a" + env "b" * Real.log (env "c" * t ^ j)) ^ i * (env "d" + env "e" * Real.log (env "f" * t ^ rr)) ^ (l - 1)) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkm, hkp, hkn, hkr, e3, e3']
    have hΦ2' : HasDerivAt (Φ "I2") ((env "g" * t) ^ k * (env "a" + env "b" * Real.log (env "c" * t ^ j)) ^ (i - 1) * (env "d" + env "e" * Real.log (env "f" * t ^ rr)) ^ l) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkm, hkq, hkn, hkr, e2, e2']
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate.body = (env "g" * t) ^ k * (env "a" + env "b" * Real.log (env "c" * t ^ j)) ^ i * (env "d" + env "e" * Real.log (env "f" * t ^ rr)) ^ l := by
      simp [rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate, eval, FieldInterpretation.real, hkm, hkp, hkq, hkn, hkr]
    set u1 := (env "g" * (env "m" + 1))⁻¹ with hu1_def
    set u2 := (env "m" + 1)⁻¹ with hu2_def
    have hU1 : env "g" * (env "m" + 1) * u1 = 1 := by rw [hu1_def]; exact mul_inv_cancel₀ hW1
    have hU2 : (env "m" + 1) * u2 = 1 := by rw [hu2_def]; exact mul_inv_cancel₀ hW2
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate.result) =
        fun w => (env "g" * w) ^ (k + 1) * (env "a" + env "b" * Real.log (env "c" * w ^ j)) ^ i * (env "d" + env "e" * Real.log (env "f" * w ^ rr)) ^ l * u1 + -1 * env "e" * env "q" * env "r" * u2 * Φ "I1" w +
          -1 * env "b" * env "n" * env "p" * u2 * Φ "I2" w := by
      funext w
      simp [rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkp, hkq, hkn, hkr, e1, hm1, hu1_def, hu2_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hz : (env "g" * t) ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k < 0
      · exact Or.inl (mul_ne_zero (hk0 h).1 (hk0 h).2)
      · exact Or.inr (by omega)
    have hz0 : (env "g" * t) ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (mul_ne_zero (hk0 h).1 (hk0 h).2)
      · exact Or.inr (by omega)
    have hd1 : HasDerivAt (fun w => (env "a" + env "b" * Real.log (env "c" * w ^ j))) (env "b" * ((j : ℝ) / t)) t :=
      ((Toolkit.hasDerivAt_log_monomial _ t j hc0).const_mul _).const_add _
    have hd2 : HasDerivAt (fun w => (env "d" + env "e" * Real.log (env "f" * w ^ rr))) (env "e" * ((rr : ℝ) / t)) t :=
      ((Toolkit.hasDerivAt_log_monomial _ t rr hf0).const_mul _).const_add _
    have hGd : HasDerivAt (fun w => (env "g" * w) ^ (k + 1)) (((k + 1 : ℤ) : ℝ) * (env "g" * t) ^ (k + 1 - 1) * (env "g" * 1)) t :=
      HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hz) ((hasDerivAt_id' t).const_mul (env "g"))
    have hAd := (hasDerivAt_zpow i _ (Or.inr hi.le)).comp t hd1
    have hBd := (hasDerivAt_zpow l _ (Or.inr hl.le)).comp t hd2
    refine ((((hGd.mul hAd).mul hBd).mul_const u1).add (hΦ1'.const_mul _) |>.add (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right, Pi.mul_apply]
    have hAi : (env "a" + env "b" * Real.log (env "c" * t ^ j)) ^ i = (env "a" + env "b" * Real.log (env "c" * t ^ j)) ^ (i - 1) * (env "a" + env "b" * Real.log (env "c" * t ^ j)) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    have hBl : (env "d" + env "e" * Real.log (env "f" * t ^ rr)) ^ l = (env "d" + env "e" * Real.log (env "f" * t ^ rr)) ^ (l - 1) * (env "d" + env "e" * Real.log (env "f" * t ^ rr)) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [Toolkit.zpow_add_one_of _ _ hz0, hAi, hBl]
    have htX1 := mul_intCast_div_self_of_monomial_pos _ t j hc0
    have htX2 := mul_intCast_div_self_of_monomial_pos _ t rr hf0
    generalize (env "g" * t) ^ k = P
    generalize (env "a" + env "b" * Real.log (env "c" * t ^ j)) ^ (i - 1) = Ya
    generalize (env "d" + env "e" * Real.log (env "f" * t ^ rr)) ^ (l - 1) = Yb
    generalize Real.log (env "c" * t ^ j) = L1 at htX1 ⊢
    generalize Real.log (env "f" * t ^ rr) = L2 at htX2 ⊢
    generalize (j : ℝ) / t = X1 at htX1 ⊢
    generalize (rr : ℝ) / t = X2 at htX2 ⊢
    clear_value u1 u2
    simp only [h_m, h_p, h_q, h_n, h_r] at hU1 hU2 ⊢
    push_cast
    linear_combination
      (P * Ya * (env "a" + env "b" * L1) * Yb * (env "d" + env "e" * L2) +
        (P * Ya * Yb * (env "d" + env "e" * L2) * env "b" * (i : ℝ) * (j : ℝ) +
          P * Ya * (env "a" + env "b" * L1) * Yb * env "e" * (l : ℝ) * (rr : ℝ)) * u2) * hU1 -
      ((P * Ya * Yb * (env "d" + env "e" * L2) * env "b" * (i : ℝ) * (j : ℝ) +
          P * Ya * (env "a" + env "b" * L1) * Yb * env "e" * (l : ℝ) * (rr : ℝ)) * env "g" * u1) * hU2 +
      (P * Ya * Yb * (env "d" + env "e" * L2) * env "b" * (i : ℝ) * env "g" * u1) * htX1 +
      (P * Ya * (env "a" + env "b" * L1) * Yb * env "e" * (l : ℝ) * env "g" * u1) * htX2

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 3.1.5 #23: rewriting as the same integral. -/
theorem rubi03_01_05Rule032TwoPowersOfLinearInLogOfXPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_05Rule032TwoPowersOfLinearInLogOfXPowerUnevaluated.conditions
      rubi03_01_05Rule032TwoPowersOfLinearInLogOfXPowerUnevaluated.body rubi03_01_05Rule032TwoPowersOfLinearInLogOfXPowerUnevaluated.result
      rubi03_01_05Rule032TwoPowersOfLinearInLogOfXPowerUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi03_01_05Rule032TwoPowersOfLinearInLogOfXPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi03_01_05Rule032TwoPowersOfLinearInLogOfXPowerUnevaluated_holds_real : rubi03_01_05Rule032TwoPowersOfLinearInLogOfXPowerUnevaluated.HoldsForAllExponents .real :=
  rubi03_01_05Rule032TwoPowersOfLinearInLogOfXPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi03_01_05Rule032TwoPowersOfLinearInLogOfXPowerUnevaluated_holds_complex : rubi03_01_05Rule032TwoPowersOfLinearInLogOfXPowerUnevaluated.HoldsForAllExponents .complex :=
  rubi03_01_05Rule032TwoPowersOfLinearInLogOfXPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 3.1.5 #25: rewriting as the same integral. -/
theorem rubi03_01_05Rule035TwoPowersOfLinearInLogOfXPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_05Rule035TwoPowersOfLinearInLogOfXPowerUnevaluated.conditions
      rubi03_01_05Rule035TwoPowersOfLinearInLogOfXPowerUnevaluated.body rubi03_01_05Rule035TwoPowersOfLinearInLogOfXPowerUnevaluated.result
      rubi03_01_05Rule035TwoPowersOfLinearInLogOfXPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi03_01_05Rule035TwoPowersOfLinearInLogOfXPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi03_01_05Rule035TwoPowersOfLinearInLogOfXPowerUnevaluated_holds_real : rubi03_01_05Rule035TwoPowersOfLinearInLogOfXPowerUnevaluated.HoldsForAllExponents .real :=
  rubi03_01_05Rule035TwoPowersOfLinearInLogOfXPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi03_01_05Rule035TwoPowersOfLinearInLogOfXPowerUnevaluated_holds_complex : rubi03_01_05Rule035TwoPowersOfLinearInLogOfXPowerUnevaluated.HoldsForAllExponents .complex :=
  rubi03_01_05Rule035TwoPowersOfLinearInLogOfXPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 3.1.5 #29: rewriting as the same integral. -/
theorem rubi03_01_05Rule040XPowerTimesTwoPowersOfLinearInLogOfXPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_05Rule040XPowerTimesTwoPowersOfLinearInLogOfXPowerUnevaluated.conditions
      rubi03_01_05Rule040XPowerTimesTwoPowersOfLinearInLogOfXPowerUnevaluated.body rubi03_01_05Rule040XPowerTimesTwoPowersOfLinearInLogOfXPowerUnevaluated.result
      rubi03_01_05Rule040XPowerTimesTwoPowersOfLinearInLogOfXPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi03_01_05Rule040XPowerTimesTwoPowersOfLinearInLogOfXPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi03_01_05Rule040XPowerTimesTwoPowersOfLinearInLogOfXPowerUnevaluated_holds_real : rubi03_01_05Rule040XPowerTimesTwoPowersOfLinearInLogOfXPowerUnevaluated.HoldsForAllExponents .real :=
  rubi03_01_05Rule040XPowerTimesTwoPowersOfLinearInLogOfXPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi03_01_05Rule040XPowerTimesTwoPowersOfLinearInLogOfXPowerUnevaluated_holds_complex : rubi03_01_05Rule040XPowerTimesTwoPowersOfLinearInLogOfXPowerUnevaluated.HoldsForAllExponents .complex :=
  rubi03_01_05Rule040XPowerTimesTwoPowersOfLinearInLogOfXPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 3.1.5 #30: rewriting as the same integral. -/
theorem rubi03_01_05Rule044LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_05Rule044LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.conditions
      rubi03_01_05Rule044LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.body rubi03_01_05Rule044LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.result
      rubi03_01_05Rule044LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi03_01_05Rule044LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p, env "r" = r at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi03_01_05Rule044LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated_holds_real : rubi03_01_05Rule044LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.HoldsForAllExponents .real :=
  rubi03_01_05Rule044LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi03_01_05Rule044LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated_holds_complex : rubi03_01_05Rule044LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.HoldsForAllExponents .complex :=
  rubi03_01_05Rule044LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 3.1.5 #13: splitting into two integrals. -/
theorem rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate.conditions
      rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate.body rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate.result
      rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := lc.ln_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  obtain ⟨hbda0, hbdb0⟩ := hbd.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬x = 0 ∨ P.powDefined x (-1) := by
    filter_upwards [hba, hbb, hbc, hbd] with x hba hbb hbc hbd
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := hbd.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬d + e * x = 0 ∨ P.powDefined (d + e * x) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd] with x hba hbb hbc hbd
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := hbd.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  clear hba hbb hbc hbd h1 h2
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W1 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t n = W2 at *
  generalize hz3 : a + b * ln1 = z3 at *
  generalize hz6 : d + e * t = z6 at *
  field_simp
  subst hz3 hz6
  grind

theorem rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate_holds_real : rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real StrictOrderLaws.real

/-- 3.1.5 #28: splitting into two integrals. -/
theorem rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate.conditions
      rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate.body rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate.result
      rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, ⟨hbb, hbc⟩, hbd⟩, ⟨hbe, hbf⟩, hbg⟩ := hF
  obtain ⟨hi1, ho1, hi2, ho2, hn1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := lc.ln_ne _ hbf.self_of_nhds
  have hbg0 := K.ne_zero _ _ hbg.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * I.ln (f * P.pow x r)) (q + (-1)) :=
    hbg.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow x n)) (p + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (g * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => g * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.ln (c * P.pow v n)) hbd.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _))).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => d + e * I.ln (f * P.pow v r)) hbg.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => f * P.pow v r) (lc.ln _ hbf.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hbe.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).fun_add
    ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * I.ln (f * P.pow t r)) (q + (-1)) = P.pow (d + e * I.ln (f * P.pow t r))
    q / (d + e * I.ln (f * P.pow t r)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbg0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbg0)).symm
  have hp2 : P.pow (a + b * I.ln (c * P.pow t n)) (p + (-1)) = P.pow (a + b * I.ln (c * P.pow t n))
    p / (a + b * I.ln (c * P.pow t n)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbd0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp3 : P.pow (g * t) (m + 1) = P.pow (g * t) m * (g * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbe hbf hbg hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  generalize P.pow (d + e * I.ln (f * P.pow t r)) (q + (-1)) = W1 at *
  generalize P.pow (a + b * I.ln (c * P.pow t n)) (p + (-1)) = W2 at *
  generalize P.pow (d + e * I.ln (f * P.pow t r)) q = W3 at *
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W4 at *
  generalize P.pow (g * t) (m + 1) = W5 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize I.ln (f * P.pow t r) = ln2 at *
  generalize P.pow (g * t) m = W6 at *
  generalize P.pow t n = W7 at *
  generalize P.pow t r = W8 at *
  have hba_g : g ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz4 : a + b * ln1 = z4 at *
  generalize hz7 : d + e * ln2 = z7 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz4 hz7
  grind

theorem rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate_holds_real : rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real StrictOrderLaws.real

/-- 3.1.5 #33: raising `p` by 1. -/
theorem rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate.conditions
      rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate.body rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate.result
      rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨⟨hba, hbb⟩, hbc⟩, ⟨hbd, hbe⟩, hbf⟩, hbg⟩ := hF
  obtain ⟨hi1, ho1, hn1, ⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := lc.ln_ne _ hbe.self_of_nhds
  have hbf0 := K.ne_zero _ _ hbf.self_of_nhds
  have hbg0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbg.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow x n)) (p + 1) :=
    hbf.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬e + f * P.pow x (m) = 0 ∨ P.powDefined (e + f * P.pow x m) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbf, hbg] with x hba hbb hbc hbd hbe hbf hbg
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_zero _ _ hbd
    have hbf0 := K.ne_zero _ _ hbf
    have hbg0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbg
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((hasDerivAt_fun_comp (f := fun v => d * P.pow (e + f * P.pow v m) r) (lc.ln _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => e + f * P.pow v m) hbb.self_of_nhds
    (((K.hasDerivAt_comp_div (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)).const_mul _)).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.ln (c * P.pow v n)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbe.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hbd.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.ln (c * P.pow t n)) (p + 1) = P.pow (a + b * I.ln (c * P.pow t n)) p
    * (a + b * I.ln (c * P.pow t n)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbf0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (m + (-1)) = P.pow t m / t ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hbf hbg hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.ln (c * P.pow t n)) (p + 1) = W1 at *
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W2 at *
  generalize I.ln (d * P.pow (e + f * P.pow t m) r) = ln1 at *
  generalize P.pow (e + f * P.pow t m) r = W3 at *
  generalize I.ln (c * P.pow t n) = ln2 at *
  generalize P.pow t (m + (-1)) = W4 at *
  generalize P.pow t m = W5 at *
  generalize P.pow t n = W6 at *
  generalize hz2 : e + f * W5 = z2 at *
  generalize hz6 : a + b * ln2 = z6 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2 hz6
  grind

theorem rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate_holds_real : rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate.HoldsForAllExponents .real :=
  rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real StrictOrderLaws.real

/-- 3.1.5 #27: rewriting as another integral. -/
theorem rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCopy_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCopy.conditions
      rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCopy.body rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCopy.result
      rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCopy.integrals rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCopy.substs := by
  intro env hcs t hF
  simp [rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨⟨hba, hbb⟩, hbc⟩, ⟨hbd, hbe⟩, hbf⟩, hbg⟩ := hF
  have hn1 := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := lc.ln_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := lc.ln_ne _ hbe.self_of_nhds
  have hbf0 := K.ne_zero _ _ hbf.self_of_nhds
  have hbg0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbg.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (I.ln (c * P.pow t n)), P.powDefined (a + b * x) p :=
    (((hasDerivAt_id' (I.ln (c * P.pow t n))).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  have hu2 : ∀ᶠ x in 𝓝 (I.ln (c * P.pow t n)), P.powDefined (d + e * x) q :=
    (((hasDerivAt_id' (I.ln (c * P.pow t n))).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbf.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => I.ln (c * P.pow v n)) h1
    (hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbb.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).const_mul
    _))).const_mul _).congr_deriv ?_
  clear hu1 hu2 hba hbb hbc hbd hbe hbf hbg h1
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W1 at *
  generalize P.pow (d + e * I.ln (c * P.pow t n)) q = W2 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t n = W3 at *
  generalize hz3 : a + b * ln1 = z3 at *
  generalize hz6 : d + e * ln1 = z6 at *
  field_simp
  subst hz3 hz6
  grind

theorem rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerate_holds_real : rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.HoldsForAllExponents .real := by
  show rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCopy.HoldsForAllExponents .real
  exact rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCopy_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 3.1.5 #1: rewriting as another integral. -/
theorem rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate.conditions
      rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate.body rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate.result
      rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, ⟨⟨hbc, hbd⟩, hbe⟩, hbf⟩ := hF
  obtain ⟨hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := lc.ln_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := lc.ln_ne _ hbd.self_of_nhds
  have hbe2 := ic.root_sq _ hbe.self_of_nhds
  have hbfu0 := ic.radicand_ne_zero_of_root_ne_zero hbe.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf.self_of_nhds)
  have hbf0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => a + b * I.ln (c * P.pow (d + e * v) n))
    (ic.root _ hbe.self_of_nhds hbfu0) (((hasDerivAt_fun_comp (f := fun v => c * P.pow (d + e * v) n)
    (lc.ln _ hbb.self_of_nhds) ((K.hasDerivAt_comp_div (f := fun v => d + e * v) hba.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _)).const_mul _).const_add
    _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  clear hba hbb hbc hbd hbe hbf h1
  generalize I.root (a + b * I.ln (c * P.pow (d + e * t) n)) 2 = z1 at *
  generalize I.ln (c * P.pow (d + e * t) n) = ln1 at *
  generalize P.pow (d + e * t) n = W1 at *
  generalize hz1 : d + e * t = z1 at *
  field_simp
  subst hz1
  grind

theorem rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate_holds_real : rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real LogDerivativeLaws.real

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansion_holds_complex_integer_exponents : rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate) rfl []
    (by simp [rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansion, rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate]) (by simp)
    rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansion_holds_real : rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansion.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate) rfl []
    (by simp [rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansion, rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate]) (by simp)
    rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate_holds_real

theorem OSR.Rubi.rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansion_holds_real_integer_exponents : rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate) rfl []
    (by simp [rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansion, rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate]) (by simp)
    rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate_holds_real_integer_exponents
