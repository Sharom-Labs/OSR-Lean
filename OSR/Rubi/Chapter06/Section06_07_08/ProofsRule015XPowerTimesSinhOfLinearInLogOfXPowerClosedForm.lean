module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_08.Lemmas.LogarithmBranches
public import OSR.Toolkit.MiscellaneousHyperbolic
import Mathlib.Tactic.Linter.Style
import OSR.Calculus -- shake: keep (Lean needs it here; no declaration says why)
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.LogarithmCutValues
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.Syntax

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- Separate branch-neutral specialization. The real parent remains available with its original guards. -/
def rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCorrectedTemplate : CalculusRule :=
  { rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy with
    conditions := Section06_07_08.conditionLogarithmRateBTimesDIsInteger :: rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy.conditions }

set_option maxHeartbeats 1600000 in
theorem rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCorrectedTemplate_holds_complex_integer_exponents : rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCorrectedTemplate.Holds .complex := by
  intro env guards t hF
  change (∀ᶠ v in 𝓝 t, Defined FieldInterpretation.complex (Function.update env "x" v) rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy.body) at hF
  have hc (g : Condition) (hg : g ∈ rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy.conditions) := guards g (List.mem_cons_of_mem _ hg)
  have jj := guards Section06_07_08.conditionLogarithmRateBTimesDIsInteger (List.mem_cons_self ..)
  simp [Section06_07_08.conditionLogarithmRateBTimesDIsInteger, Condition.Holds, Defined, eval] at jj
  obtain ⟨j,hj⟩ := jj
  have ej := (FieldInterpretation.complex.toInt?_eq _ _).mp hj
  by_cases ht : eval FieldInterpretation.complex (Function.update env "x" t) Toolkit.logArg ∈ Complex.slitPlane
  · exact rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy_integrand_on_log_branch env hc t ht hF
  rcases hn : FieldInterpretation.complex.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy, Defined, eval, hn] at h
  have hNZ : ∀ᶠ v in 𝓝 t, env "c"*v^n ≠ 0 := by
    filter_upwards [hF] with v hv
    trigSimp [rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy, Defined, eval, hn] at hv
    change FieldInterpretation.complex.lnDefined _
    tauto
  have hs (v : ℂ) (hw : env "c"*v^n ≠ 0) := Section06_07_08.sinh_and_cosh_of_log_branch_shift (env "a") (env "b") (env "d") _ j ej hw
  have hshiftg (g : Condition) (hg : g ∈ rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy.conditions) : g.Holds FieldInterpretation.complex (Section06_07_08.assignmentWithNegatedC env) := by
    have hold := hc g hg
    simp [rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy] at hg
    rcases hg with rfl | rfl <;> exact hold
  have hray : eval FieldInterpretation.complex (Function.update (Section06_07_08.assignmentWithNegatedC env) "x" t) Toolkit.logArg ∈ Complex.slitPlane := by
    trigSimp [Toolkit.logArg, eval, Section06_07_08.assignmentWithNegatedC, hn, neg_mul] at ht ⊢
    exact (Complex.mem_slitPlane_or_neg_mem_slitPlane hNZ.self_of_nhds).resolve_left ht
  have lnEval (w : ℂ) : FieldInterpretation.complex.ln w = Complex.log w := rfl
  have lnflip (w : ℂ) : FieldInterpretation.complex.lnDefined (-w) ↔ FieldInterpretation.complex.lnDefined w :=
    neg_ne_zero
  have sinhDef (w : ℂ) : FieldInterpretation.complex.fnDefined .sinh w := trivial
  have coshDef (w : ℂ) : FieldInterpretation.complex.fnDefined .cosh w := trivial
  have hshiftF : ∀ᶠ v in 𝓝 t, Defined FieldInterpretation.complex (Function.update (Section06_07_08.assignmentWithNegatedC env) "x" v) rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy.body := by
    filter_upwards [hF] with v hv
    trigSimp [rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCorrectedTemplate, rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy, Defined, eval, Section06_07_08.assignmentWithNegatedC, hn, neg_mul, lnflip, sinhDef, coshDef] at hv ⊢
    exact hv
  obtain ⟨hd, hh⟩ := rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy_integrand_on_log_branch (Section06_07_08.assignmentWithNegatedC env) hshiftg t hray hshiftF
  constructor
  · filter_upwards [hd] with v hv
    trigSimp [rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCorrectedTemplate, rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy, Defined, eval, Section06_07_08.assignmentWithNegatedC, hn, neg_mul, lnflip, sinhDef, coshDef] at hv ⊢
    exact hv
  · have eqF : eval FieldInterpretation.complex (Function.update (Section06_07_08.assignmentWithNegatedC env) "x" t) rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy.body =
        eval FieldInterpretation.complex (Function.update env "x" t) rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy.body := by
      obtain ⟨s,c⟩ := hs t hNZ.self_of_nhds
      trigSimp [rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy, eval, Section06_07_08.assignmentWithNegatedC, hn, neg_mul, lnEval, s,c]
    rw [eqF] at hh
    apply hh.congr_of_eventuallyEq
    filter_upwards [hNZ] with v hv
    obtain ⟨s,c⟩ := hs v hv
    trigSimp [rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCorrectedTemplate, rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy, eval, Section06_07_08.assignmentWithNegatedC, hn, neg_mul, lnEval, s,c]

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- `rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerate`, stated through its shared definition. -/
def rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerate : CalculusRule := rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy

/-- counterexample: The source admits a neighbourhood crossing the principal logarithm cut. The result is discontinuous there, as witnessed by OSR.NextMisc.rubi678r13Nondeg_counterexample_complex. -/
theorem rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerate_not_holds_complex_integer_exponents : ¬ rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerate.Holds .complex := by
  show ¬ rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy.Holds .complex
  show ¬ AntiderivativeHoldsUnderConditions FieldInterpretation.complex "x" rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy.conditions rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy.body rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy.result
  let env : String → ℂ := fun s => if s="b" then (2:ℂ)⁻¹ else if s="c" ∨ s="d" ∨ s="e" ∨ s="n" then 1 else 0
  have in1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i0 : intValue? (0 : ℂ) = some (0) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i1 : intValue? (1 : ℂ) = some (1) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  intro rule
  have guards : ∀ g ∈ rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy.conditions, g.Holds FieldInterpretation.complex env := by
    norm_num [rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy, Condition.Holds, Defined, eval, FieldInterpretation.complex, env, in1, i0, i1, i2]
  have nonzero : ∀ᶠ w in 𝓝 (-1 : ℂ), w ≠ 0 := isOpen_ne.mem_nhds (by norm_num)
  have hdom : ∀ᶠ w in 𝓝 (-1 : ℂ), Defined FieldInterpretation.complex (Function.update env "x" w) rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy.body := by
    filter_upwards [nonzero] with w hw
    norm_num [rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy, Defined, eval, FieldInterpretation.complex, env, in1, i0, i1, i2, hw]
  have hc := (rule env guards (-1) hdom).2.continuousAt
  let P : ℂ × ℂ → ℂ := fun z => (4/3)*z.1*Complex.sinh ((2:ℂ)⁻¹*z.2) -
    (2/3)*z.1*Complex.cosh ((2:ℂ)⁻¹*z.2)
  have rep : (fun w : ℂ => eval FieldInterpretation.complex (Function.update env "x" w) rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy.result) =
      fun w => P (w, Complex.log w) := by
    funext w
    simp [P, rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy, eval, FieldInterpretation.complex, env, in1, i1, i2]
    ring
  rw [rep] at hc
  have eq := Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) hc
  dsimp [P] at eq
  simp only [mul_neg, Complex.sinh_neg, Complex.cosh_neg, Section06_07_08.complex_sinh_inv_two_mul_pi_mul_I, Toolkit.complex_cosh_half_pi_mul_I] at eq
  apply Complex.I_ne_zero
  linear_combination (-3/8 : ℂ)*eq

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
local macro "trigObligation" "(" t:tactic ")" : tactic =>
  `(tactic| ($t <;> trigDomain))

set_option maxHeartbeats 1600000 in
theorem rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerate_holds_real_integer_exponents : rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerate.Holds .real := by
  show rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy.Holds .real
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy.conditions rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy.body rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy.result
  refine antiderivative_holds_of_symbolic_derivative_on_open DerivativeLaws.real _ _ ?_
  intro env hc t hF
  rcases hm : FieldInterpretation.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy, Defined, eval, hm] at h
  have em := (FieldInterpretation.real.toInt?_eq _ _).mp hm
  rcases hn : FieldInterpretation.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy, Defined, eval, hn] at h
  have en := (FieldInterpretation.real.toInt?_eq _ _).mp hn
  have intN3 : FieldInterpretation.real.toInt? (-3:ℝ) = some (-3) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have intN2 : FieldInterpretation.real.toInt? (-2:ℝ) = some (-2) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have intN1 : FieldInterpretation.real.toInt? (-1:ℝ) = some (-1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int0 : FieldInterpretation.real.toInt? (0:ℝ) = some (0) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int1 : FieldInterpretation.real.toInt? (1:ℝ) = some (1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int2 : FieldInterpretation.real.toInt? (2:ℝ) = some (2) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int3 : FieldInterpretation.real.toInt? (3:ℝ) = some (3) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int4 : FieldInterpretation.real.toInt? (4:ℝ) = some (4) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have u0 : FieldInterpretation.real.toInt? ((env "m" + (1))) = some (m + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u1 : FieldInterpretation.real.toInt? (((env "m" + (1)) + (-1))) = some m :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u2 : FieldInterpretation.real.toInt? ((env "n" + (-1))) = some (n - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have g0 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)) (by simp [rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at g0
  have g1 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)) (by simp [rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at g1
  have hd := hF.self_of_nhds
  trigSimp [rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at hd
  have dm : m<0 → ((env "e"*t))≠0 := by trigSimp [ne_eq, mul_eq_zero] at hd ⊢; tauto
  have dt : n<0 → t ≠ 0 := by clear * - hd; tauto
  have logPos : 0 < env "c"*t^n := by change FieldInterpretation.real.lnDefined _; clear * - hd; tauto
  have negm0 : m<0 → ((env "e"*t))≠0 := by intro h; apply dm; omega
  have posm0 : ((env "e"*t))≠0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (negm0 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at negm0 posm0
  have negm1 : (m + 1)<0 → ((env "e"*t))≠0 := by intro h; apply dm; omega
  have posm1 : ((env "e"*t))≠0 ∨ 0 ≤ (m + 1) := by by_cases h : (m + 1)<0; exact Or.inl (negm1 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at negm1 posm1
  have negn0 : n<0 → (t)≠0 := by intro h; apply dt; omega
  have posn0 : (t)≠0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (negn0 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at negn0 posn0
  have hclog := (mul_ne_zero_iff.mp (ne_of_gt logPos)).1
  have hnlog := (mul_ne_zero_iff.mp (ne_of_gt logPos)).2
  have hlnOk : DerivativeLaws.real.lnOk (env "c"*t^n) := logPos
  have src0 : m<0 → ((env "e" * t)) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd0S5 : (m + 1)<0 → ((env "e" * t))≠0 := by
    intro h
    negativeDomain src0
  have od0S5 : ((env "e" * t))≠0 ∨ 0 ≤ (m + 1) := by by_cases h : (m + 1)<0; exact Or.inl (nd0S5 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd0S5 od0S5
  have src1 : n<0 → (t) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd1S4 : n<0 → (t)≠0 := by
    intro h
    negativeDomain src1
  have od1S4 : (t)≠0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (nd1S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd1S4 od1S4
  have sinhDef (x : ℝ) : FieldInterpretation.real.fnDefined .sinh x := trivial
  have coshDef (x : ℝ) : FieldInterpretation.real.fnDefined .cosh x := trivial
  clear hc hF
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, sinhDef, coshDef])
  · trigSimp [rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, sinhDef, coshDef, derivativeExpr]
    have sM : (env "e"*t)^(m+1) = (env "e"*t)^m*(env "e"*t) := by
      apply zpow_succ_eq_zpow_mul_self
      by_cases h : m<0; exact Or.inl (dm h); exact Or.inr (by omega)
    simp only [sM]
    have weight := cast_succ_mul_zpow_succ t (n-1)
    rw [show n-1+1=n by omega, ← en] at weight
    generalize (env "e"*t)^m = M
    generalize t^(n-1) = N0 at weight ⊢
    generalize t^n = N at hnlog logPos weight ⊢
    field_simp
    grobner

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 6.7.8 #13: closed form. -/
theorem rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (lc : LogDerivativeLaws I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy.conditions
      rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy.body rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy.result := by
  intro env hcs t hF
  simp [rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, ⟨hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨hn1, hn2⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := lc.ln_ne _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.cosh (d * (a + b * I.ln (c * P.pow x n))) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  refine ⟨by tauto, ?_⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => e * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.sinh _)
    ((((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _))).mul_const _).fun_add
    ((((K.hasDerivAt_comp_div (f := fun v => e * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.cosh _)
    ((((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _))).mul_const _)).congr_deriv ?_
  have hp1 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 hd1 hp1
  have hsc0 := fc.hsq (d * (a + b * I.ln (c * P.pow t n)))
  generalize I.fn UnaryOperation.sinh (d * (a + b * I.ln (c * P.pow t n))) = sh1 at *
  generalize I.fn UnaryOperation.cosh (d * (a + b * I.ln (c * P.pow t n))) = ch1 at *
  generalize P.pow (e * t) (m + 1) = W1 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (e * t) m = W2 at *
  generalize P.pow t n = W3 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  generalize hw1 : b ^ 2 * d ^ 2 * n ^ 2 + -(m + 1) ^ 2 = w1 at *
  generalize hw2 : b ^ 2 * d ^ 2 * e * n ^ 2 + -(e * (m + 1) ^ 2) = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerate_holds_real : rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerate.HoldsForAllExponents .real := .of_off_all_cuts_real <| by
  show rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy.HoldsOffAllCuts .real
  exact rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real LogDerivativeLaws.real

end

end OSR.Rubi
