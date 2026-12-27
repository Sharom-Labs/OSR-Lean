module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Toolkit.LogarithmProducts
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter03.Section03_01_05.ProofsRules001To015OfPowersOfLinearInLog
import OSR.SymbolicDerivative.RealLaws
import OSR.SymbolicDerivative.Substitution
import OSR.Toolkit.ConstantFactorSubstitution
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.IntegerValues
import OSR.Toolkit.LogarithmCutValues
import OSR.Toolkit.SummandsAndFactors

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
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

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

theorem rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerate_holds_real : rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.HoldsForAllExponents .real := .of_off_all_cuts_real <| by
  show rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCopy.HoldsOffAllCuts .real
  exact rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitutionNondegenerateCopy_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real

end

end OSR.Rubi
