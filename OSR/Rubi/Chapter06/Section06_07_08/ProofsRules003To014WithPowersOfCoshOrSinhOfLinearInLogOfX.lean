module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_08.Lemmas.LogarithmBranches
public import OSR.Rubi.Chapter06.Section06_07_08.StatedRules001To054
public import OSR.Toolkit.MiscellaneousHyperbolic
import Mathlib.Tactic.Linter.Style
import OSR.Rubi.Chapter06.Section06_07_08.ProofsRule015XPowerTimesSinhOfLinearInLogOfXPowerClosedForm
import OSR.Rubi.Chapter06.Section06_07_08.ProofsRule016XPowerTimesCoshOfLinearInLogOfXPowerClosedForm
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LogarithmCutValues
import OSR.Toolkit.Syntax

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus OSR.Toolkit Filter Topology

def Section06_07_08.assignmentWithEOneAndMZero (env : String → ℂ) (s : String) : ℂ :=
  if s="e" then 1 else if s="m" then 0 else env s

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- The logarithm has either integer frequency or constant input. -/
def Section06_07_08.conditionBTimesDIsIntegerOrNIsZero : Condition := .or conditionLogarithmRateBTimesDIsInteger (.eq (.var "n") (.int 0))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

/-- The extra guard expresses integer log frequency or constant log input. -/
def rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedFormNondegenerate : CalculusRule := { rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm with
  id := rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm.id ++ "Nondegenerate"
  conditions := rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm.conditions ++ [Section06_07_08.conditionBTimesDIsIntegerOrNIsZero] }

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- Keep the source expression, replacement and every nonresonance guard. -/
def rubi06_07_08Rule013PowerOfSinhOfLinearInLogOfXPowerSubstitutionBranchSafe : CalculusRule :=
  { rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy with
    conditions := Section06_07_08.conditionBTimesDIsIntegerOrNIsZero :: rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy.conditions }

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

noncomputable def Section06_07_08.assignmentWithLogarithmMovedToA (env : String → ℂ) (s : String) : ℂ :=
  if s = "a" then env "a" + env "b" * Complex.log (env "c")
  else if s = "c" then 1 else env s

set_option maxHeartbeats 1600000 in
theorem rubi06_07_08Rule013PowerOfSinhOfLinearInLogOfXPowerSubstitutionBranchSafe_holds_complex_integer_exponents : rubi06_07_08Rule013PowerOfSinhOfLinearInLogOfXPowerSubstitutionBranchSafe.Holds .complex := by
  intro env guards t hF
  change (∀ᶠ v in 𝓝 t, Defined FieldInterpretation.complex (Function.update env "x" v) rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy.body) at hF
  have hc (g : Condition) (hg : g ∈ rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy.conditions) := guards g (List.mem_cons_of_mem _ hg)
  have disj := guards Section06_07_08.conditionBTimesDIsIntegerOrNIsZero (List.mem_cons_self ..)
  change Section06_07_08.conditionLogarithmRateBTimesDIsInteger.Holds FieldInterpretation.complex env ∨ (Condition.eq (.var "n") (.int 0)).Holds FieldInterpretation.complex env at disj
  rcases disj with hi | hz
  · apply rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCorrectedTemplate_holds_complex_integer_exponents env _ t hF
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact hi
    · exact hc _ hg
  · have hz' : env "n" = 0 := by simpa [Condition.Holds, Defined, eval] using hz
    have hn : FieldInterpretation.complex.toInt? (env "n") = some (0 : ℤ) :=
      (FieldInterpretation.complex.toInt?_eq _ _).mpr (by simpa only [Int.cast_zero] using hz')
    have hlog : FieldInterpretation.complex.lnDefined (env "c") := by
      have w := hF.self_of_nhds
      trigSimp [rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy, Defined, eval, hn] at w
      tauto
    have hone : FieldInterpretation.complex.lnDefined (1 : ℂ) := one_ne_zero
    have l1 : FieldInterpretation.complex.ln (1:ℂ) = 0 := Complex.log_one
    have lnEval (w : ℂ) : FieldInterpretation.complex.ln w = Complex.log w := rfl
    have sinhDef (w : ℂ) : FieldInterpretation.complex.fnDefined .sinh w := trivial
    have coshDef (w : ℂ) : FieldInterpretation.complex.fnDefined .cosh w := trivial
    have hcs (g : Condition) (hg : g ∈ rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy.conditions) : g.Holds FieldInterpretation.complex (Section06_07_08.assignmentWithLogarithmMovedToA env) := by
      have hold := hc g hg
      simp [rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy] at hg
      rcases hg with rfl | rfl <;> exact hold
    have hray : eval FieldInterpretation.complex (Function.update (Section06_07_08.assignmentWithLogarithmMovedToA env) "x" t) Toolkit.logArg ∈ Complex.slitPlane := by
      trigSimp [Toolkit.logArg, eval, Section06_07_08.assignmentWithLogarithmMovedToA, hn]
    have hresetF : ∀ᶠ v in 𝓝 t, Defined FieldInterpretation.complex (Function.update (Section06_07_08.assignmentWithLogarithmMovedToA env) "x" v) rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy.body := by
      filter_upwards [hF] with v hv
      trigSimp [rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy, Defined, eval, Section06_07_08.assignmentWithLogarithmMovedToA, hn, hlog, hone, sinhDef, coshDef] at hv ⊢
      exact hv
    obtain ⟨hd, hh⟩ := rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy_integrand_on_log_branch (Section06_07_08.assignmentWithLogarithmMovedToA env) hcs t hray hresetF
    constructor
    · filter_upwards [hd] with v hv
      trigSimp [rubi06_07_08Rule013PowerOfSinhOfLinearInLogOfXPowerSubstitutionBranchSafe, rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy, Defined, eval, Section06_07_08.assignmentWithLogarithmMovedToA, hn, hlog, hone, sinhDef, coshDef] at hv ⊢
      exact hv
    · have eqF : eval FieldInterpretation.complex (Function.update (Section06_07_08.assignmentWithLogarithmMovedToA env) "x" t) rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy.body =
          eval FieldInterpretation.complex (Function.update env "x" t) rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy.body := by
        trigSimp [rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy, eval, Section06_07_08.assignmentWithLogarithmMovedToA, hn, l1, lnEval]
      rw [eqF] at hh
      apply hh.congr_of_eventuallyEq
      filter_upwards with v
      trigSimp [rubi06_07_08Rule013PowerOfSinhOfLinearInLogOfXPowerSubstitutionBranchSafe, rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy, eval, Section06_07_08.assignmentWithLogarithmMovedToA, hn, l1, lnEval]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedFormNondegenerate_holds_complex_integer_exponents : rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedFormNondegenerate.Holds .complex := by
  intro env guards t source
  have g0 := guards _ (show rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm.conditions[0]! ∈ rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedFormNondegenerate.conditions by simp [rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedFormNondegenerate,rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm])
  have gb := guards Section06_07_08.conditionBTimesDIsIntegerOrNIsZero (by simp [rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedFormNondegenerate])
  have gext : ∀ g ∈ rubi06_07_08Rule013PowerOfSinhOfLinearInLogOfXPowerSubstitutionBranchSafe.conditions, g.Holds FieldInterpretation.complex (Section06_07_08.assignmentWithEOneAndMZero env) := by
    normalise [rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedFormNondegenerate,rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm,rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy,rubi06_07_08Rule013PowerOfSinhOfLinearInLogOfXPowerSubstitutionBranchSafe,Section06_07_08.conditionBTimesDIsIntegerOrNIsZero,Section06_07_08.conditionLogarithmRateBTimesDIsInteger, Condition.Holds, Defined, eval, FieldInterpretation.complex, Section06_07_08.assignmentWithEOneAndMZero] at g0 gb ⊢
    tauto
  have src : ∀ᶠ z in 𝓝 t, Defined FieldInterpretation.complex (Function.update (Section06_07_08.assignmentWithEOneAndMZero env) "x" z) rubi06_07_08Rule013PowerOfSinhOfLinearInLogOfXPowerSubstitutionBranchSafe.body := by
    filter_upwards [source] with z hz
    normalise [rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedFormNondegenerate,rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm,rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy,rubi06_07_08Rule013PowerOfSinhOfLinearInLogOfXPowerSubstitutionBranchSafe,Section06_07_08.assignmentWithEOneAndMZero,Defined,eval,FieldInterpretation.complex] at hz ⊢
    exact hz
  have R := rubi06_07_08Rule013PowerOfSinhOfLinearInLogOfXPowerSubstitutionBranchSafe_holds_complex_integer_exponents (Section06_07_08.assignmentWithEOneAndMZero env) gext t src
  simpa [rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedFormNondegenerate,rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm,rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy,rubi06_07_08Rule013PowerOfSinhOfLinearInLogOfXPowerSubstitutionBranchSafe,Section06_07_08.assignmentWithEOneAndMZero,Defined,eval,FieldInterpretation.complex] using R

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm_holds_real_integer_exponents : rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm.conditions rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm.body rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm.result
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm, Defined, eval, FieldInterpretation.real, hk_n] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have ht := hF.self_of_nhds
  simp [rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm, Defined, eval, FieldInterpretation.real, i2, im1, hk_n] at ht
  obtain ⟨hpos0, hpos⟩ : (kn < 0 → t ≠ 0) ∧ 0 < env "c" * t ^ kn := by
    first | exact ht | exact ht.1
  have hor : t ≠ 0 ∨ 0 ≤ kn := by
    by_cases h : kn < 0
    · exact Or.inl (hpos0 h)
    · exact Or.inr (by omega)
  have hne : env "c" * t ^ kn ≠ 0 := hpos.ne'
  have hL := (Real.hasDerivAt_log hne).comp t ((hasDerivAt_zpow kn t hor).const_mul (env "c"))
  have hkey : t * ((env "c" * t ^ kn)⁻¹ * (env "c" * ((kn : ℝ) * t ^ (kn - 1)))) = kn := by
    rcases eq_or_ne t 0 with h0 | h0
    · have h1 : (t : ℝ) ^ kn ≠ 0 := fun h => hne (by rw [h, mul_zero])
      have hk0 : kn = 0 := by
        by_contra hk; rw [h0] at h1; exact h1 (zero_zpow kn hk)
      subst hk0; simp
    · have hc0 : env "c" ≠ 0 := fun h => hne (by rw [h, zero_mul])
      rw [zpow_sub_one₀ h0]
      field_simp
  obtain ⟨Q, hQ, hkQ⟩ : ∃ Q : ℝ, (env "c" * t ^ kn)⁻¹ * (env "c" * ((kn : ℝ) * t ^ (kn - 1))) = Q ∧ t * Q = kn :=
    ⟨_, rfl, hkey⟩
  rw [hQ] at hL
  have hθ := ((hL.const_mul (env "b")).const_add (env "a")).const_mul (env "d")
  have hS := (Real.hasDerivAt_sinh _).comp t hθ
  have hC := (Real.hasDerivAt_cosh _).comp t hθ
  have hcd := hc _ (List.mem_cons_self)
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, i2, im1] at hcd
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    simp [rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm, Defined, eval, FieldInterpretation.real, i2, im1, hk_n] at hw ⊢
    tauto
  · have hF0 := ((((hasDerivAt_id t).mul (Real.hasDerivAt_sinh _ |>.comp t hθ)).neg).mul_const (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 + -1)⁻¹).add
      ((((hasDerivAt_id t).const_mul (env "b" * env "d" * env "n")).mul (Real.hasDerivAt_cosh _ |>.comp t hθ)).mul_const (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 + -1)⁻¹)
    convert hF0 using 1
    · funext v; simp [rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm, eval, FieldInterpretation.real, i2, im1, hk_n, Function.comp_def]; try (first | ring1 | simp | (left; ring1))
    · simp [rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm, eval, FieldInterpretation.real, i2, im1, hk_n, Function.comp_def]
      have hr := Real.cosh_sq_sub_sinh_sq (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ kn)))
      generalize Real.sinh (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ kn))) = S at *
      generalize Real.cosh (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ kn))) = C at *
      rw [hkn] at hcd ⊢
      have hK : env "d" ^ 2 * env "b" ^ 2 * (kn : ℝ) ^ 2 + -1 ≠ 0 := by intro h; apply hcd; linear_combination h
      have hK' : env "b" ^ 2 * env "d" ^ 2 * (kn : ℝ) ^ 2 + -1 ≠ 0 := by intro h; apply hcd; linear_combination h
      field_simp
      linear_combination (0) * hr + (-env "b"*env "d"*(-C + S*env "b"*env "d"*(kn:ℝ))) * hkQ

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedFormNondegenerate_holds_real_integer_exponents : rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedFormNondegenerate.Holds .real := by
  intro env guards t source
  apply rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm_holds_real_integer_exponents env _ t source
  exact fun g hg => guards g (List.mem_append_left _ hg)

/-- The extra guard expresses integer log frequency or constant log input. -/
def rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedFormNondegenerate : CalculusRule := { rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedForm with
  id := rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedForm.id ++ "Nondegenerate"
  conditions := rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedForm.conditions ++ [Section06_07_08.conditionBTimesDIsIntegerOrNIsZero] }

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- Keep the source expression, replacement and every nonresonance guard. -/
def rubi06_07_08Rule014PowerOfCoshOfLinearInLogOfXPowerSubstitutionBranchSafe : CalculusRule :=
  { rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy with
    conditions := Section06_07_08.conditionBTimesDIsIntegerOrNIsZero :: rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy.conditions }

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

set_option maxHeartbeats 1600000 in
theorem rubi06_07_08Rule014PowerOfCoshOfLinearInLogOfXPowerSubstitutionBranchSafe_holds_complex_integer_exponents : rubi06_07_08Rule014PowerOfCoshOfLinearInLogOfXPowerSubstitutionBranchSafe.Holds .complex := by
  intro env guards t hF
  change (∀ᶠ v in 𝓝 t, Defined FieldInterpretation.complex (Function.update env "x" v) rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy.body) at hF
  have hc (g : Condition) (hg : g ∈ rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy.conditions) := guards g (List.mem_cons_of_mem _ hg)
  have disj := guards Section06_07_08.conditionBTimesDIsIntegerOrNIsZero (List.mem_cons_self ..)
  change Section06_07_08.conditionLogarithmRateBTimesDIsInteger.Holds FieldInterpretation.complex env ∨ (Condition.eq (.var "n") (.int 0)).Holds FieldInterpretation.complex env at disj
  rcases disj with hi | hz
  · apply rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCorrectedTemplate_holds_complex_integer_exponents env _ t hF
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact hi
    · exact hc _ hg
  · have hz' : env "n" = 0 := by simpa [Condition.Holds, Defined, eval] using hz
    have hn : FieldInterpretation.complex.toInt? (env "n") = some (0 : ℤ) :=
      (FieldInterpretation.complex.toInt?_eq _ _).mpr (by simpa only [Int.cast_zero] using hz')
    have hlog : FieldInterpretation.complex.lnDefined (env "c") := by
      have w := hF.self_of_nhds
      trigSimp [rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy, Defined, eval, hn] at w
      tauto
    have hone : FieldInterpretation.complex.lnDefined (1 : ℂ) := one_ne_zero
    have l1 : FieldInterpretation.complex.ln (1:ℂ) = 0 := Complex.log_one
    have lnEval (w : ℂ) : FieldInterpretation.complex.ln w = Complex.log w := rfl
    have sinhDef (w : ℂ) : FieldInterpretation.complex.fnDefined .sinh w := trivial
    have coshDef (w : ℂ) : FieldInterpretation.complex.fnDefined .cosh w := trivial
    have hcs (g : Condition) (hg : g ∈ rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy.conditions) : g.Holds FieldInterpretation.complex (Section06_07_08.assignmentWithLogarithmMovedToA env) := by
      have hold := hc g hg
      simp [rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy] at hg
      rcases hg with rfl | rfl <;> exact hold
    have hray : eval FieldInterpretation.complex (Function.update (Section06_07_08.assignmentWithLogarithmMovedToA env) "x" t) Toolkit.logArg ∈ Complex.slitPlane := by
      trigSimp [Toolkit.logArg, eval, Section06_07_08.assignmentWithLogarithmMovedToA, hn]
    have hresetF : ∀ᶠ v in 𝓝 t, Defined FieldInterpretation.complex (Function.update (Section06_07_08.assignmentWithLogarithmMovedToA env) "x" v) rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy.body := by
      filter_upwards [hF] with v hv
      trigSimp [rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy, Defined, eval, Section06_07_08.assignmentWithLogarithmMovedToA, hn, hlog, hone, sinhDef, coshDef] at hv ⊢
      exact hv
    obtain ⟨hd, hh⟩ := rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy_integrand_on_log_branch (Section06_07_08.assignmentWithLogarithmMovedToA env) hcs t hray hresetF
    constructor
    · filter_upwards [hd] with v hv
      trigSimp [rubi06_07_08Rule014PowerOfCoshOfLinearInLogOfXPowerSubstitutionBranchSafe, rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy, Defined, eval, Section06_07_08.assignmentWithLogarithmMovedToA, hn, hlog, hone, sinhDef, coshDef] at hv ⊢
      exact hv
    · have eqF : eval FieldInterpretation.complex (Function.update (Section06_07_08.assignmentWithLogarithmMovedToA env) "x" t) rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy.body =
          eval FieldInterpretation.complex (Function.update env "x" t) rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy.body := by
        trigSimp [rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy, eval, Section06_07_08.assignmentWithLogarithmMovedToA, hn, l1, lnEval]
      rw [eqF] at hh
      apply hh.congr_of_eventuallyEq
      filter_upwards with v
      trigSimp [rubi06_07_08Rule014PowerOfCoshOfLinearInLogOfXPowerSubstitutionBranchSafe, rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy, eval, Section06_07_08.assignmentWithLogarithmMovedToA, hn, l1, lnEval]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedFormNondegenerate_holds_complex_integer_exponents : rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedFormNondegenerate.Holds .complex := by
  intro env guards t source
  have g0 := guards _ (show rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedForm.conditions[0]! ∈ rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedFormNondegenerate.conditions by simp [rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedFormNondegenerate,rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedForm])
  have gb := guards Section06_07_08.conditionBTimesDIsIntegerOrNIsZero (by simp [rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedFormNondegenerate])
  have gext : ∀ g ∈ rubi06_07_08Rule014PowerOfCoshOfLinearInLogOfXPowerSubstitutionBranchSafe.conditions, g.Holds FieldInterpretation.complex (Section06_07_08.assignmentWithEOneAndMZero env) := by
    normalise [rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedFormNondegenerate,rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedForm,rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy,rubi06_07_08Rule014PowerOfCoshOfLinearInLogOfXPowerSubstitutionBranchSafe,Section06_07_08.conditionBTimesDIsIntegerOrNIsZero,Section06_07_08.conditionLogarithmRateBTimesDIsInteger, Condition.Holds, Defined, eval, FieldInterpretation.complex, Section06_07_08.assignmentWithEOneAndMZero] at g0 gb ⊢
    tauto
  have src : ∀ᶠ z in 𝓝 t, Defined FieldInterpretation.complex (Function.update (Section06_07_08.assignmentWithEOneAndMZero env) "x" z) rubi06_07_08Rule014PowerOfCoshOfLinearInLogOfXPowerSubstitutionBranchSafe.body := by
    filter_upwards [source] with z hz
    normalise [rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedFormNondegenerate,rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedForm,rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy,rubi06_07_08Rule014PowerOfCoshOfLinearInLogOfXPowerSubstitutionBranchSafe,Section06_07_08.assignmentWithEOneAndMZero,Defined,eval,FieldInterpretation.complex] at hz ⊢
    exact hz
  have R := rubi06_07_08Rule014PowerOfCoshOfLinearInLogOfXPowerSubstitutionBranchSafe_holds_complex_integer_exponents (Section06_07_08.assignmentWithEOneAndMZero env) gext t src
  simpa [rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedFormNondegenerate,rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedForm,rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy,rubi06_07_08Rule014PowerOfCoshOfLinearInLogOfXPowerSubstitutionBranchSafe,Section06_07_08.assignmentWithEOneAndMZero,Defined,eval,FieldInterpretation.complex] using R

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedForm_holds_real_integer_exponents : rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedForm.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedForm.conditions rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedForm.body rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedForm.result
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedForm, Defined, eval, FieldInterpretation.real, hk_n] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have ht := hF.self_of_nhds
  simp [rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedForm, Defined, eval, FieldInterpretation.real, i2, im1, hk_n] at ht
  obtain ⟨hpos0, hpos⟩ : (kn < 0 → t ≠ 0) ∧ 0 < env "c" * t ^ kn := by
    first | exact ht | exact ht.1
  have hor : t ≠ 0 ∨ 0 ≤ kn := by
    by_cases h : kn < 0
    · exact Or.inl (hpos0 h)
    · exact Or.inr (by omega)
  have hne : env "c" * t ^ kn ≠ 0 := hpos.ne'
  have hL := (Real.hasDerivAt_log hne).comp t ((hasDerivAt_zpow kn t hor).const_mul (env "c"))
  have hkey : t * ((env "c" * t ^ kn)⁻¹ * (env "c" * ((kn : ℝ) * t ^ (kn - 1)))) = kn := by
    rcases eq_or_ne t 0 with h0 | h0
    · have h1 : (t : ℝ) ^ kn ≠ 0 := fun h => hne (by rw [h, mul_zero])
      have hk0 : kn = 0 := by
        by_contra hk; rw [h0] at h1; exact h1 (zero_zpow kn hk)
      subst hk0; simp
    · have hc0 : env "c" ≠ 0 := fun h => hne (by rw [h, zero_mul])
      rw [zpow_sub_one₀ h0]
      field_simp
  obtain ⟨Q, hQ, hkQ⟩ : ∃ Q : ℝ, (env "c" * t ^ kn)⁻¹ * (env "c" * ((kn : ℝ) * t ^ (kn - 1))) = Q ∧ t * Q = kn :=
    ⟨_, rfl, hkey⟩
  rw [hQ] at hL
  have hθ := ((hL.const_mul (env "b")).const_add (env "a")).const_mul (env "d")
  have hS := (Real.hasDerivAt_sinh _).comp t hθ
  have hC := (Real.hasDerivAt_cosh _).comp t hθ
  have hcd := hc _ (List.mem_cons_self)
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, i2, im1] at hcd
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    simp [rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedForm, Defined, eval, FieldInterpretation.real, i2, im1, hk_n] at hw ⊢
    tauto
  · have hF0 := ((((hasDerivAt_id t).mul (Real.hasDerivAt_cosh _ |>.comp t hθ)).neg).mul_const (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 + -1)⁻¹).add
      ((((hasDerivAt_id t).const_mul (env "b" * env "d" * env "n")).mul (Real.hasDerivAt_sinh _ |>.comp t hθ)).mul_const (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 + -1)⁻¹)
    convert hF0 using 1
    · funext v; simp [rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedForm, eval, FieldInterpretation.real, i2, im1, hk_n, Function.comp_def]; try (first | ring1 | simp | (left; ring1))
    · simp [rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedForm, eval, FieldInterpretation.real, i2, im1, hk_n, Function.comp_def]
      have hr := Real.cosh_sq_sub_sinh_sq (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ kn)))
      generalize Real.sinh (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ kn))) = S at *
      generalize Real.cosh (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ kn))) = C at *
      rw [hkn] at hcd ⊢
      have hK : env "d" ^ 2 * env "b" ^ 2 * (kn : ℝ) ^ 2 + -1 ≠ 0 := by intro h; apply hcd; linear_combination h
      have hK' : env "b" ^ 2 * env "d" ^ 2 * (kn : ℝ) ^ 2 + -1 ≠ 0 := by intro h; apply hcd; linear_combination h
      field_simp
      linear_combination (0) * hr + (-env "b"*env "d"*(C*env "b"*env "d"*(kn:ℝ) - S)) * hkQ

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedFormNondegenerate_holds_real_integer_exponents : rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedFormNondegenerate.Holds .real := by
  intro env guards t source
  apply rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedForm_holds_real_integer_exponents env _ t source
  exact fun g hg => guards g (List.mem_append_left _ hg)

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

theorem Section06_07_08.complex_sinh_half_pi_mul_I : Complex.sinh ((2:ℂ)⁻¹ * ((Real.pi : ℂ)*Complex.I)) = Complex.I := by
  rw [show (2:ℂ)⁻¹ * ((Real.pi:ℂ)*Complex.I) = ((Real.pi:ℂ)/2)*Complex.I by ring,
    Complex.sinh_mul_I, Complex.sin_pi_div_two, one_mul]

noncomputable def rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm.sharedSampleAssignment (s : String) : ℂ :=
  if s="b" then 2⁻¹ else if s ∈ ["c","d","n"] then 1 else 0

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs : tactic
macro_rules
  | `(tactic| normalise [$xs,*]) => `(tactic| first | solve | simp [$xs,*] | (simp [$xs,*] <;> norm_num))

/-- counterexample: Both source powers are defined near −1. The principal logarithm has limiting values ±πi. Hyperbolic sine at half those arguments has opposite values; the result has two distinct limits. -/
theorem rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm_not_holds_complex_integer_exponents : ¬ rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm.Holds .complex := by
  intro rule
  have guards : ∀ g ∈ rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm.conditions, g.Holds FieldInterpretation.complex rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm.sharedSampleAssignment := by
    normalise [rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm,Condition.Holds,Defined,eval,FieldInterpretation.complex,rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm.sharedSampleAssignment]
  have dom : ∀ᶠ z in 𝓝 (-1:ℂ), Defined FieldInterpretation.complex (Function.update rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm.sharedSampleAssignment "x" z) rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm.body := by
    filter_upwards [eventually_ne_nhds (show (-1:ℂ)≠0 by norm_num)] with z hz
    normalise [rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm,Defined,eval,FieldInterpretation.complex,rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm.sharedSampleAssignment,hz]
  have hc := ((rule rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm.sharedSampleAssignment guards (-1) dom).2).continuousAt
  let P (p : ℂ × ℂ) := (-p.1*Complex.sinh (2⁻¹*p.2))*(-3/4:ℂ)⁻¹ +
    ((2:ℂ)⁻¹*p.1*Complex.cosh (2⁻¹*p.2))*(-3/4:ℂ)⁻¹
  have rep : (fun z : ℂ => eval FieldInterpretation.complex (Function.update rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm.sharedSampleAssignment "x" z) rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm.result) = fun z => P (z,Complex.log z) := by
    funext z
    normalise [rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm,P,rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm.sharedSampleAssignment,eval,FieldInterpretation.complex]
  change ContinuousAt (fun z : ℂ => eval FieldInterpretation.complex (Function.update rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm.sharedSampleAssignment "x" z) rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm.result) (-1) at hc
  rw [rep] at hc
  have eq := Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) hc
  dsimp [P] at eq
  simp only [mul_neg,Complex.sinh_neg,Complex.cosh_neg,Toolkit.complex_cosh_half_pi_mul_I,Section06_07_08.complex_sinh_half_pi_mul_I] at eq
  apply Complex.I_ne_zero
  linear_combination (-3/8:ℂ)*eq

/-- counterexample: Both source powers are defined near −1. The principal logarithm has limiting values ±πi. Hyperbolic sine at half those arguments has opposite values; the result has two distinct limits. -/
theorem rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedForm_not_holds_complex_integer_exponents : ¬ rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedForm.Holds .complex := by
  intro rule
  have guards : ∀ g ∈ rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedForm.conditions, g.Holds FieldInterpretation.complex rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm.sharedSampleAssignment := by
    normalise [rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedForm,Condition.Holds,Defined,eval,FieldInterpretation.complex,rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm.sharedSampleAssignment]
  have dom : ∀ᶠ z in 𝓝 (-1:ℂ), Defined FieldInterpretation.complex (Function.update rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm.sharedSampleAssignment "x" z) rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedForm.body := by
    filter_upwards [eventually_ne_nhds (show (-1:ℂ)≠0 by norm_num)] with z hz
    normalise [rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedForm,Defined,eval,FieldInterpretation.complex,rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm.sharedSampleAssignment,hz]
  have hc := ((rule rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm.sharedSampleAssignment guards (-1) dom).2).continuousAt
  let P (p : ℂ × ℂ) := (-p.1*Complex.cosh (2⁻¹*p.2))*(-3/4:ℂ)⁻¹ +
    ((2:ℂ)⁻¹*p.1*Complex.sinh (2⁻¹*p.2))*(-3/4:ℂ)⁻¹
  have rep : (fun z : ℂ => eval FieldInterpretation.complex (Function.update rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm.sharedSampleAssignment "x" z) rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedForm.result) = fun z => P (z,Complex.log z) := by
    funext z
    normalise [rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedForm,P,rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm.sharedSampleAssignment,eval,FieldInterpretation.complex]
  change ContinuousAt (fun z : ℂ => eval FieldInterpretation.complex (Function.update rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm.sharedSampleAssignment "x" z) rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedForm.result) (-1) at hc
  rw [rep] at hc
  have eq := Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) hc
  dsimp [P] at eq
  simp only [mul_neg,Complex.sinh_neg,Complex.cosh_neg,Toolkit.complex_cosh_half_pi_mul_I,Section06_07_08.complex_sinh_half_pi_mul_I] at eq
  apply Complex.I_ne_zero
  linear_combination (3/4:ℂ)*eq

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 6.7.8 #3: closed form. -/
theorem rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (lc : LogDerivativeLaws I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm.conditions
      rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm.body rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm.result := by
  intro env hcs t hF
  simp [rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  have hn1 := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := lc.ln_ne _ hb2.self_of_nhds
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.cosh (d * (a + b * I.ln (c * P.pow x n))) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  refine ⟨by tauto, ?_⟩
  refine (((((hasDerivAt_id' t).fun_mul (hasDerivAt_fun_comp (f := fun v => d * (a + b * I.ln (c * P.pow v n)))
    (fc.sinh _) ((((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hb2.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hb1.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _))).mul_const _).fun_neg).fun_add
    ((((hasDerivAt_id' t).const_mul _).fun_mul (hasDerivAt_fun_comp (f := fun v => d *
    (a + b * I.ln (c * P.pow v n))) (fc.cosh _) ((((hasDerivAt_fun_comp (f := fun v => c * P.pow v n)
    (lc.ln _ hb2.self_of_nhds) ((K.hasDerivAt_comp_div (f := fun v => v) hb1.self_of_nhds
    (hasDerivAt_id' t)).const_mul _)).const_mul _).const_add _).const_mul _))).mul_const
    _)).congr_deriv ?_
  clear hb1 hb2 hb3
  have hsc0 := fc.hsq (d * (a + b * I.ln (c * P.pow t n)))
  generalize I.fn UnaryOperation.sinh (d * (a + b * I.ln (c * P.pow t n))) = sh1 at *
  generalize I.fn UnaryOperation.cosh (d * (a + b * I.ln (c * P.pow t n))) = ch1 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t n = W1 at *
  generalize hw1 : b ^ 2 * d ^ 2 * n ^ 2 + -1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm_holds_real : rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm.HoldsForAllExponents .real :=
  rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real LogDerivativeLaws.real

/-- 6.7.8 #4: closed form. -/
theorem rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedForm_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (lc : LogDerivativeLaws I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedForm.conditions
      rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedForm.body rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedForm.result := by
  intro env hcs t hF
  simp [rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  have hn1 := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := lc.ln_ne _ hb2.self_of_nhds
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.sinh (d * (a + b * I.ln (c * P.pow x n))) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  refine ⟨by tauto, ?_⟩
  refine (((((hasDerivAt_id' t).fun_mul (hasDerivAt_fun_comp (f := fun v => d * (a + b * I.ln (c * P.pow v n)))
    (fc.cosh _) ((((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hb2.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hb1.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _))).mul_const _).fun_neg).fun_add
    ((((hasDerivAt_id' t).const_mul _).fun_mul (hasDerivAt_fun_comp (f := fun v => d *
    (a + b * I.ln (c * P.pow v n))) (fc.sinh _) ((((hasDerivAt_fun_comp (f := fun v => c * P.pow v n)
    (lc.ln _ hb2.self_of_nhds) ((K.hasDerivAt_comp_div (f := fun v => v) hb1.self_of_nhds
    (hasDerivAt_id' t)).const_mul _)).const_mul _).const_add _).const_mul _))).mul_const
    _)).congr_deriv ?_
  clear hb1 hb2 hb3
  have hsc0 := fc.hsq (d * (a + b * I.ln (c * P.pow t n)))
  generalize I.fn UnaryOperation.sinh (d * (a + b * I.ln (c * P.pow t n))) = sh1 at *
  generalize I.fn UnaryOperation.cosh (d * (a + b * I.ln (c * P.pow t n))) = ch1 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t n = W1 at *
  generalize hw1 : b ^ 2 * d ^ 2 * n ^ 2 + -1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedForm_holds_real : rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedForm.HoldsForAllExponents .real :=
  rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedForm_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real LogDerivativeLaws.real

/-- 6.7.8 #3: closed form. -/
theorem rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (lc : LogDerivativeLaws I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedFormNondegenerate.conditions
      rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedFormNondegenerate.body rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedFormNondegenerate, rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    at hcs hF ⊢
  generalize env "ConditionHoldsWithPowers" = ConditionHoldsWithPowers, env "ReauthLog" = ReauthLog, env "a" = a, env "b" = b, env
    "c" = c, env "d" = d, env "env" = env, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := lc.ln_ne _ hb2.self_of_nhds
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.cosh (d * (a + b * I.ln (c * P.pow x n))) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  refine ⟨by tauto, ?_⟩
  refine (((((hasDerivAt_id' t).fun_mul (hasDerivAt_fun_comp (f := fun v => d * (a + b * I.ln (c * P.pow v n)))
    (fc.sinh _) ((((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hb2.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hb1.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _))).mul_const _).fun_neg).fun_add
    ((((hasDerivAt_id' t).const_mul _).fun_mul (hasDerivAt_fun_comp (f := fun v => d *
    (a + b * I.ln (c * P.pow v n))) (fc.cosh _) ((((hasDerivAt_fun_comp (f := fun v => c * P.pow v n)
    (lc.ln _ hb2.self_of_nhds) ((K.hasDerivAt_comp_div (f := fun v => v) hb1.self_of_nhds
    (hasDerivAt_id' t)).const_mul _)).const_mul _).const_add _).const_mul _))).mul_const
    _)).congr_deriv ?_
  clear hb1 hb2 hb3
  have hsc0 := fc.hsq (d * (a + b * I.ln (c * P.pow t n)))
  generalize I.fn UnaryOperation.sinh (d * (a + b * I.ln (c * P.pow t n))) = sh1 at *
  generalize I.fn UnaryOperation.cosh (d * (a + b * I.ln (c * P.pow t n))) = ch1 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t n = W1 at *
  generalize hw1 : b ^ 2 * d ^ 2 * n ^ 2 + -1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedFormNondegenerate_holds_real : rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real LogDerivativeLaws.real

/-- 6.7.8 #4: closed form. -/
theorem rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (lc : LogDerivativeLaws I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedFormNondegenerate.conditions
      rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedFormNondegenerate.body rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedFormNondegenerate, rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    at hcs hF ⊢
  generalize env "ConditionHoldsWithPowers" = ConditionHoldsWithPowers, env "ReauthLog" = ReauthLog, env "a" = a, env "b" = b, env
    "c" = c, env "d" = d, env "env" = env, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := lc.ln_ne _ hb2.self_of_nhds
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.sinh (d * (a + b * I.ln (c * P.pow x n))) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  refine ⟨by tauto, ?_⟩
  refine (((((hasDerivAt_id' t).fun_mul (hasDerivAt_fun_comp (f := fun v => d * (a + b * I.ln (c * P.pow v n)))
    (fc.cosh _) ((((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hb2.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hb1.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _))).mul_const _).fun_neg).fun_add
    ((((hasDerivAt_id' t).const_mul _).fun_mul (hasDerivAt_fun_comp (f := fun v => d *
    (a + b * I.ln (c * P.pow v n))) (fc.sinh _) ((((hasDerivAt_fun_comp (f := fun v => c * P.pow v n)
    (lc.ln _ hb2.self_of_nhds) ((K.hasDerivAt_comp_div (f := fun v => v) hb1.self_of_nhds
    (hasDerivAt_id' t)).const_mul _)).const_mul _).const_add _).const_mul _))).mul_const
    _)).congr_deriv ?_
  clear hb1 hb2 hb3
  have hsc0 := fc.hsq (d * (a + b * I.ln (c * P.pow t n)))
  generalize I.fn UnaryOperation.sinh (d * (a + b * I.ln (c * P.pow t n))) = sh1 at *
  generalize I.fn UnaryOperation.cosh (d * (a + b * I.ln (c * P.pow t n))) = ch1 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t n = W1 at *
  generalize hw1 : b ^ 2 * d ^ 2 * n ^ 2 + -1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedFormNondegenerate_holds_real : rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real LogDerivativeLaws.real

end

end OSR.Rubi
