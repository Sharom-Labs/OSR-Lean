module

public import OSR.FractionalPower.Functions
public import OSR.Rubi.Chapter06.Section06_07_08.StatedRules001To054
public import OSR.Toolkit.MiscellaneousHyperbolic
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Rubi.Chapter06.Section06_07_08.ProofsRules031To054
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.Syntax
import OSR.Toolkit.TrigonometricValues

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.complex,
    assignmentWithSubstitutedIntegralValues, substitutedValueAt, assignmentWithIntegralValues, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [$r:ident,$e:ident])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply Filter.Eventually.and
       all_goals first | (apply _root_.OSR.Rubi.Section06_07_08.eventually_ne_zero_of_continuousAt; fun_prop; norm_num) | filter_upwards with w; simp))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.complex,
    assignmentWithSubstitutedIntegralValues, substitutedValueAt, assignmentWithIntegralValues, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [$r:ident,$e:ident])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply Filter.Eventually.and
       all_goals first | (apply _root_.OSR.Rubi.Section04_07_08.eventually_ne_zero_of_continuousAt; fun_prop; norm_num) | filter_upwards with w; simp))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.complex,
    assignmentWithSubstitutedIntegralValues, substitutedValueAt, assignmentWithIntegralValues, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [$r:ident,$e:ident])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply Filter.Eventually.and
       all_goals first | (apply _root_.OSR.Rubi.Section01_02_01_02.eventually_ne_zero_of_continuousAt; fun_prop; norm_num) | filter_upwards with w; simp))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus OSR.Toolkit Filter Topology

def Section06_07_08.assignmentWithEOneAndMZero (env : String → ℂ) (s : String) : ℂ :=
  if s="e" then 1 else if s="m" then 0 else env s

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- Standard OSR integer membership, applied to the coefficient of the logarithm. -/
def Section06_07_08.conditionLogarithmRateBTimesDIsInteger : Condition := .int (.app2 .mul (.var "b") (.var "d"))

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

noncomputable def Section06_07_08.assignmentWithNegatedC (env : String → ℂ) (s : String) : ℂ :=
  if s = "a" then env "a" + env "b" * Complex.log (-1)
  else if s = "c" then -env "c" else env s

/-- Integer frequency cancels the jump when the logarithm is read using the opposite ray. -/
theorem Section06_07_08.sinh_and_cosh_of_log_branch_shift (a b d w : ℂ) (j : ℤ) (hj : b*d = (j : ℂ)) (hw : w ≠ 0) :
    FieldInterpretation.complex.fn .sinh (d*((a+b*Complex.log (-1))+b*Complex.log (-w))) =
      FieldInterpretation.complex.fn .sinh (d*(a+b*Complex.log w)) ∧
    FieldInterpretation.complex.fn .cosh (d*((a+b*Complex.log (-1))+b*Complex.log (-w))) =
      FieldInterpretation.complex.fn .cosh (d*(a+b*Complex.log w)) := by
  have he :
      Complex.exp (d*((a+b*Complex.log (-1))+b*Complex.log (-w))) =
        Complex.exp (d*(a+b*Complex.log w)) := by
    have old : d*(a+b*Complex.log w) = d*a + (j:ℂ)*Complex.log w := by rw [← hj]; ring
    have new : d*((a+b*Complex.log (-1))+b*Complex.log (-w)) =
        d*a + ((j:ℂ)*Complex.log (-1)+(j:ℂ)*Complex.log (-w)) := by rw [← hj]; ring
    rw [new, old, Complex.exp_add, Complex.exp_add, Complex.exp_add,
      Complex.exp_int_mul, Complex.exp_int_mul, Complex.exp_int_mul,
      Complex.exp_log (by norm_num : (-1:ℂ) ≠ 0), Complex.exp_log (neg_ne_zero.mpr hw),
      Complex.exp_log hw, ← mul_zpow, neg_one_mul, neg_neg]
  change Complex.sinh _ = Complex.sinh _ ∧ Complex.cosh _ = Complex.cosh _
  simp only [Complex.sinh, Complex.cosh, Complex.exp_neg, he, and_self]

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

/-- Separate branch-neutral specialization. The real parent remains available with its original guards. -/
def rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCorrectedTemplate : CalculusRule :=
  { rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy with
    conditions := Section06_07_08.conditionLogarithmRateBTimesDIsInteger :: rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy.conditions }

set_option maxHeartbeats 1600000 in
theorem rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCorrectedTemplate_holds_complex_integer_exponents : rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCorrectedTemplate.Holds .complex := by
  intro env guards t hF
  change (∀ᶠ v in 𝓝 t, Defined FieldInterpretation.complex (Function.update env "x" v) rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy.body) at hF
  have hc (g : Condition) (hg : g ∈ rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy.conditions) := guards g (List.mem_cons_of_mem _ hg)
  have jj := guards Section06_07_08.conditionLogarithmRateBTimesDIsInteger (List.mem_cons_self ..)
  simp [Section06_07_08.conditionLogarithmRateBTimesDIsInteger, Condition.Holds, Defined, eval] at jj
  obtain ⟨j,hj⟩ := jj
  have ej := (FieldInterpretation.complex.toInt?_eq _ _).mp hj
  by_cases ht : eval FieldInterpretation.complex (Function.update env "x" t) Toolkit.logArg ∈ Complex.slitPlane
  · exact rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy_integrand_on_log_branch env hc t ht hF
  rcases hn : FieldInterpretation.complex.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy, Defined, eval, hn] at h
  have hNZ : ∀ᶠ v in 𝓝 t, env "c"*v^n ≠ 0 := by
    filter_upwards [hF] with v hv
    trigSimp [rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy, Defined, eval, hn] at hv
    change FieldInterpretation.complex.lnDefined _
    tauto
  have hs (v : ℂ) (hw : env "c"*v^n ≠ 0) := Section06_07_08.sinh_and_cosh_of_log_branch_shift (env "a") (env "b") (env "d") _ j ej hw
  have hshiftg (g : Condition) (hg : g ∈ rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy.conditions) : g.Holds FieldInterpretation.complex (Section06_07_08.assignmentWithNegatedC env) := by
    have hold := hc g hg
    simp [rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy] at hg
    rcases hg with rfl | rfl <;> exact hold
  have hray : eval FieldInterpretation.complex (Function.update (Section06_07_08.assignmentWithNegatedC env) "x" t) Toolkit.logArg ∈ Complex.slitPlane := by
    trigSimp [Toolkit.logArg, eval, Section06_07_08.assignmentWithNegatedC, hn, neg_mul] at ht ⊢
    exact (Complex.mem_slitPlane_or_neg_mem_slitPlane hNZ.self_of_nhds).resolve_left ht
  have lnEval (w : ℂ) : FieldInterpretation.complex.ln w = Complex.log w := rfl
  have lnflip (w : ℂ) : FieldInterpretation.complex.lnDefined (-w) ↔ FieldInterpretation.complex.lnDefined w :=
    neg_ne_zero
  have sinhDef (w : ℂ) : FieldInterpretation.complex.fnDefined .sinh w := trivial
  have coshDef (w : ℂ) : FieldInterpretation.complex.fnDefined .cosh w := trivial
  have hshiftF : ∀ᶠ v in 𝓝 t, Defined FieldInterpretation.complex (Function.update (Section06_07_08.assignmentWithNegatedC env) "x" v) rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy.body := by
    filter_upwards [hF] with v hv
    trigSimp [rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCorrectedTemplate, rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy, Defined, eval, Section06_07_08.assignmentWithNegatedC, hn, neg_mul, lnflip, sinhDef, coshDef] at hv ⊢
    exact hv
  obtain ⟨hd, hh⟩ := rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy_integrand_on_log_branch (Section06_07_08.assignmentWithNegatedC env) hshiftg t hray hshiftF
  constructor
  · filter_upwards [hd] with v hv
    trigSimp [rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCorrectedTemplate, rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy, Defined, eval, Section06_07_08.assignmentWithNegatedC, hn, neg_mul, lnflip, sinhDef, coshDef] at hv ⊢
    exact hv
  · have eqF : eval FieldInterpretation.complex (Function.update (Section06_07_08.assignmentWithNegatedC env) "x" t) rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy.body =
        eval FieldInterpretation.complex (Function.update env "x" t) rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy.body := by
      obtain ⟨s,c⟩ := hs t hNZ.self_of_nhds
      trigSimp [rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy, eval, Section06_07_08.assignmentWithNegatedC, hn, neg_mul, lnEval, s,c]
    rw [eqF] at hh
    apply hh.congr_of_eventuallyEq
    filter_upwards [hNZ] with v hv
    obtain ⟨s,c⟩ := hs v hv
    trigSimp [rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCorrectedTemplate, rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy, eval, Section06_07_08.assignmentWithNegatedC, hn, neg_mul, lnEval, s,c]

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
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

/-- `rubi06_07_08Rule027PowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansion`, stated through its shared definition. -/
def rubi06_07_08Rule027PowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansion : CalculusRule := { Toolkit.logarithmPowerTimesSinhOfLogarithmRule with
  id := "integration.rubi06_07_08Rule027PowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansion"
  conditions := Toolkit.logarithmPowerTimesSinhOfLogarithmRule.conditions ++
    [.ne (.var "h") (.int 0), .ne (.var "f") (.int 0), .ne (.var "g") (.int 0), .ne (.var "m") (.int 0), .ne (.var "q") (.int 0), .ne (.var "d") (.int 0), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0), .ne (.var "n") (.int 0)] }

/-- `rubi06_07_08Rule028PowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansion`, stated through its shared definition. -/
def rubi06_07_08Rule028PowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansion : CalculusRule := { Toolkit.logarithmPowerTimesCoshOfLogarithmRule with
  id := "integration.rubi06_07_08Rule028PowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansion"
  conditions := Toolkit.logarithmPowerTimesCoshOfLogarithmRule.conditions ++
    [.ne (.var "h") (.int 0), .ne (.var "f") (.int 0), .ne (.var "g") (.int 0), .ne (.var "m") (.int 0), .ne (.var "q") (.int 0), .ne (.var "d") (.int 0), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0), .ne (.var "n") (.int 0)] }

end

section
open OSR OSR.Calculus

theorem Section06_07_08.hyperbolicOfLogarithmExpansion_real (sh : Bool) : Toolkit.HyperbolicOfLogarithmExpansion FieldInterpretation.real sh := by
  intro a b d y k e pos
  change 0<y at pos
  have posE := Toolkit.exp_mul_add_mul_log_eq_zpow_real a b d y k e pos
  have negE := Toolkit.exp_mul_add_mul_log_eq_zpow_real a b (-d) y (-k) (by push_cast;linear_combination -e) pos
  simp only [neg_mul,mul_neg] at negE
  cases sh <;> simp only [FieldInterpretation.real,Bool.false_eq_true,ite_false,ite_true,Toolkit.negatedIfValue,neg_mul,
    Real.sinh_eq,Real.cosh_eq] <;> rw [posE,negE] <;> ring

theorem Section06_07_08.hyperbolicOfLogarithmExpansion_complex (sh : Bool) : Toolkit.HyperbolicOfLogarithmExpansion FieldInterpretation.complex sh := by
  intro a b d y k e nz
  change y≠0 at nz
  have posE := Toolkit.exp_mul_add_mul_log_eq_zpow_complex a b d y k e nz
  have negE := Toolkit.exp_mul_add_mul_log_eq_zpow_complex a b (-d) y (-k) (by push_cast;linear_combination -e) nz
  simp only [neg_mul,mul_neg] at negE
  cases sh <;> simp only [FieldInterpretation.complex,Bool.false_eq_true,ite_false,ite_true,Toolkit.negatedIfValue,neg_mul,
    Complex.sinh,Complex.cosh] <;> rw [posE,negE] <;> ring

/-- `rubi06_07_08Rule027PowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionNondegenerate`, stated through its shared definition. -/
def rubi06_07_08Rule027PowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionNondegenerate : CalculusRule := { Toolkit.logarithmPowerTimesSinhOfLogarithmRuleNondegenerate with id := "integration.rubi06_07_08Rule027PowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionNondegenerate" }

theorem rubi06_07_08Rule027PowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionNondegenerate_holds_real_integer_exponents : rubi06_07_08Rule027PowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionNondegenerate.Holds .real := by
  show Toolkit.logarithmPowerTimesSinhOfLogarithmRuleNondegenerate.Holds .real
  exact Toolkit.hyperbolic_of_logarithm_expansion_holds .real true (Section06_07_08.hyperbolicOfLogarithmExpansion_real true) (fun _ h => h.ne')

/-- `rubi06_07_08Rule028PowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionNondegenerate`, stated through its shared definition. -/
def rubi06_07_08Rule028PowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionNondegenerate : CalculusRule := { Toolkit.logarithmPowerTimesCoshOfLogarithmRuleNondegenerate with id := "integration.rubi06_07_08Rule028PowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionNondegenerate" }

theorem rubi06_07_08Rule028PowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionNondegenerate_holds_real_integer_exponents : rubi06_07_08Rule028PowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionNondegenerate.Holds .real := by
  show Toolkit.logarithmPowerTimesCoshOfLogarithmRuleNondegenerate.Holds .real
  exact Toolkit.hyperbolic_of_logarithm_expansion_holds .real false (Section06_07_08.hyperbolicOfLogarithmExpansion_real false) (fun _ h => h.ne')

theorem rubi06_07_08Rule027PowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionNondegenerate_holds_complex_integer_exponents : rubi06_07_08Rule027PowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionNondegenerate.Holds .complex := by
  show Toolkit.logarithmPowerTimesSinhOfLogarithmRuleNondegenerate.Holds .complex
  exact Toolkit.hyperbolic_of_logarithm_expansion_holds .complex true (Section06_07_08.hyperbolicOfLogarithmExpansion_complex true) (fun _ h => h)

theorem rubi06_07_08Rule028PowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionNondegenerate_holds_complex_integer_exponents : rubi06_07_08Rule028PowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionNondegenerate.Holds .complex := by
  show Toolkit.logarithmPowerTimesCoshOfLogarithmRuleNondegenerate.Holds .complex
  exact Toolkit.hyperbolic_of_logarithm_expansion_holds .complex false (Section06_07_08.hyperbolicOfLogarithmExpansion_complex false) (fun _ h => h)

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem Section06_07_08.complex_sinh_inv_two_mul_pi_mul_I : Complex.sinh ((2:ℂ)⁻¹ * ((Real.pi : ℂ)*Complex.I)) = Complex.I := by
  rw [show (2:ℂ)⁻¹ * ((Real.pi:ℂ)*Complex.I) = ((Real.pi:ℂ)/2)*Complex.I by ring,
    Complex.sinh_mul_I, Complex.sin_pi_div_two, one_mul]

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

/-- `rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerate`, stated through its shared definition. -/
def rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerate : CalculusRule := rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy

/-- counterexample: The source admits a neighbourhood crossing the principal logarithm cut. The result is discontinuous there, as witnessed by OSR.NextMisc.rubi678r14Nondeg_counterexample_complex. -/
theorem rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerate_not_holds_complex_integer_exponents : ¬ rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerate.Holds .complex := by
  show ¬ rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy.Holds .complex
  show ¬ AntiderivativeHoldsUnderConditions FieldInterpretation.complex "x" rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy.conditions rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy.body rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy.result
  let env : String → ℂ := fun s => if s="b" then (2:ℂ)⁻¹ else if s="c" ∨ s="d" ∨ s="e" ∨ s="n" then 1 else 0
  have in1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i0 : intValue? (0 : ℂ) = some (0) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i1 : intValue? (1 : ℂ) = some (1) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  intro rule
  have guards : ∀ g ∈ rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy.conditions, g.Holds FieldInterpretation.complex env := by
    norm_num [rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy, Condition.Holds, Defined, eval, FieldInterpretation.complex, env, in1, i0, i1, i2]
  have nonzero : ∀ᶠ w in 𝓝 (-1 : ℂ), w ≠ 0 := isOpen_ne.mem_nhds (by norm_num)
  have hdom : ∀ᶠ w in 𝓝 (-1 : ℂ), Defined FieldInterpretation.complex (Function.update env "x" w) rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy.body := by
    filter_upwards [nonzero] with w hw
    norm_num [rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy, Defined, eval, FieldInterpretation.complex, env, in1, i0, i1, i2, hw]
  have hc := (rule env guards (-1) hdom).2.continuousAt
  let P : ℂ × ℂ → ℂ := fun z => (4/3)*z.1*Complex.cosh ((2:ℂ)⁻¹*z.2) -
    (2/3)*z.1*Complex.sinh ((2:ℂ)⁻¹*z.2)
  have rep : (fun w : ℂ => eval FieldInterpretation.complex (Function.update env "x" w) rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy.result) =
      fun w => P (w, Complex.log w) := by
    funext w
    simp [P, rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy, eval, FieldInterpretation.complex, env, in1, i1, i2]
    ring
  rw [rep] at hc
  have eq := Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) hc
  dsimp [P] at eq
  simp only [mul_neg, Complex.sinh_neg, Complex.cosh_neg, Section06_07_08.complex_sinh_inv_two_mul_pi_mul_I, Toolkit.complex_cosh_half_pi_mul_I] at eq
  apply Complex.I_ne_zero
  linear_combination (3/4 : ℂ)*eq

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopyNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .sinh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app1 .sinh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p"))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.var "p")) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app1 .cosh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app1 .sinh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.var "p")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .sinh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)]
  priority := 9831
  description := "RUBI 6.7.8 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:15" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#15"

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
theorem rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopyNondegenerate_holds_real_integer_exponents : rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopyNondegenerate.conditions rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopyNondegenerate.body rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopyNondegenerate.result rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopyNondegenerate.integrals
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real _ (leftSummandOrSelfOfSum rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopyNondegenerate.result) (rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopyNondegenerate.integrals[0]!.2) (leftFactorOfLastSummandOrOne rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopyNondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hc t hF
  rcases hm : FieldInterpretation.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, hm] at h
  have em := (FieldInterpretation.real.toInt?_eq _ _).mp hm
  rcases hn : FieldInterpretation.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, hn] at h
  have en := (FieldInterpretation.real.toInt?_eq _ _).mp hn
  rcases hp : FieldInterpretation.real.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    trigSimp [rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, hp] at h
  have ep := (FieldInterpretation.real.toInt?_eq _ _).mp hp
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
  have u2 : FieldInterpretation.real.toInt? ((env "p" + (-1))) = some (p - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u3 : FieldInterpretation.real.toInt? ((env "n" + (-1))) = some (n - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have u4 : FieldInterpretation.real.toInt? ((env "p" + -1)) = some (p - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u5 : FieldInterpretation.real.toInt? (((env "p" + -1) + (-1))) = some (p - 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u6 : FieldInterpretation.real.toInt? ((env "p" + -2)) = some (p - 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have g1 := hc (.gt (.var "p") (.int 1)) (by simp [rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopyNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6] at g1
  have G1 : ((1):ℤ) < p := by
    change ((1):ℝ) < env "p" at g1
    rw [ep] at g1
    exact_mod_cast g1
  have g2 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)) (by simp [rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopyNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6] at g2
  have g3 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)) (by simp [rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopyNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6] at g3
  have hd := hF.self_of_nhds
  trigSimp [rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6] at hd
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
  have nd0S4 : m<0 → ((env "e" * t))≠0 := by
    intro h
    negativeDomain src0
  have od0S4 : ((env "e" * t))≠0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (nd0S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd0S4 od0S4
  have nd0S5 : (m + 1)<0 → ((env "e" * t))≠0 := by
    intro h
    negativeDomain src0
  have od0S5 : ((env "e" * t))≠0 ∨ 0 ≤ (m + 1) := by by_cases h : (m + 1)<0; exact Or.inl (nd0S5 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd0S5 od0S5
  have src1 : p<0 → (FieldInterpretation.real.fn .sinh ((env "d" * (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * ((t) ^ (n))))))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd1S2 : (p - 2)<0 → (FieldInterpretation.real.fn .sinh ((env "d" * (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * ((t) ^ (n)))))))))≠0 := by
    intro h
    negativeDomain src1
  have od1S2 : (FieldInterpretation.real.fn .sinh ((env "d" * (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * ((t) ^ (n)))))))))≠0 ∨ 0 ≤ (p - 2) := by by_cases h : (p - 2)<0; exact Or.inl (nd1S2 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd1S2 od1S2
  have nd1S3 : (p - 1)<0 → (FieldInterpretation.real.fn .sinh ((env "d" * (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * ((t) ^ (n)))))))))≠0 := by
    intro h
    negativeDomain src1
  have od1S3 : (FieldInterpretation.real.fn .sinh ((env "d" * (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * ((t) ^ (n)))))))))≠0 ∨ 0 ≤ (p - 1) := by by_cases h : (p - 1)<0; exact Or.inl (nd1S3 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd1S3 od1S3
  have nd1S4 : p<0 → (FieldInterpretation.real.fn .sinh ((env "d" * (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * ((t) ^ (n)))))))))≠0 := by
    intro h
    negativeDomain src1
  have od1S4 : (FieldInterpretation.real.fn .sinh ((env "d" * (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * ((t) ^ (n)))))))))≠0 ∨ 0 ≤ p := by by_cases h : p<0; exact Or.inl (nd1S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd1S4 od1S4
  have src2 : n<0 → (t) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd2S4 : n<0 → (t)≠0 := by
    intro h
    negativeDomain src2
  have od2S4 : (t)≠0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (nd2S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd2S4 od2S4
  have sinhDef (x : ℝ) : FieldInterpretation.real.fnDefined .sinh x := trivial
  have coshDef (x : ℝ) : FieldInterpretation.real.fnDefined .cosh x := trivial
  clear hc hF
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6, sinhDef, coshDef])
  · trigSimp [rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6, sinhDef, coshDef, derivativeExpr]
    have sM : (env "e"*t)^(m+1) = (env "e"*t)^m*(env "e"*t) := by
      apply zpow_succ_eq_zpow_mul_self
      by_cases h : m<0; exact Or.inl (dm h); exact Or.inr (by omega)
    simp only [sM]
    have weight := cast_succ_mul_zpow_succ t (n-1)
    rw [show n-1+1=n by omega, ← en] at weight
    have sP0 : (FieldInterpretation.real.fn .sinh ((env "d" * (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * ((t) ^ (n)))))))))^(p-1) = (FieldInterpretation.real.fn .sinh ((env "d" * (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * ((t) ^ (n)))))))))^(p-2)*(FieldInterpretation.real.fn .sinh ((env "d" * (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * ((t) ^ (n))))))))) := by
      simpa only [show p-2+1=p-1 by omega] using zpow_succ_eq_zpow_mul_self (FieldInterpretation.real.fn .sinh ((env "d" * (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * ((t) ^ (n))))))))) (p-2) (Or.inr (by omega))
    have sP1 : (FieldInterpretation.real.fn .sinh ((env "d" * (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * ((t) ^ (n)))))))))^p = (FieldInterpretation.real.fn .sinh ((env "d" * (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * ((t) ^ (n)))))))))^(p-1)*(FieldInterpretation.real.fn .sinh ((env "d" * (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * ((t) ^ (n))))))))) := by
      simpa only [show p-1+1=p by omega] using zpow_succ_eq_zpow_mul_self (FieldInterpretation.real.fn .sinh ((env "d" * (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * ((t) ^ (n))))))))) (p-1) (Or.inr (by omega))
    have hyp : (FieldInterpretation.real.fn .cosh ((env "d" * (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * ((t) ^ (n)))))))))^2 - (FieldInterpretation.real.fn .sinh ((env "d" * (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * ((t) ^ (n)))))))))^2 = 1 := Real.cosh_sq_sub_sinh_sq _
    simp only [sP1,sP0]
    generalize (FieldInterpretation.real.fn .sinh ((env "d" * (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * ((t) ^ (n)))))))))^(p-2) = P
    generalize (env "e"*t)^m = M
    generalize t^(n-1) = N0 at weight ⊢
    generalize t^n = N at hnlog logPos weight hyp ⊢
    have hE : env "e" ≠ 0 := by intro he; simp [he] at g3
    have hD : env "d"^2 * env "b"^2 * env "p"^2 * env "n"^2 + -(env "m"+1)^2 ≠ 0 := by intro h; apply g2; linear_combination h
    field_simp
    field_simp [hE,hD]
    clear * - weight hyp
    grobner

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReduction with non-degeneracy conditions (numerically checked) -/
def rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .cosh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app1 .cosh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p"))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.var "p")) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app1 .sinh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app1 .cosh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.var "p")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .cosh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)]
  priority := 9832
  description := "RUBI 6.7.8 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:16" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#16"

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
theorem rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate_holds_real_integer_exponents : rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate.conditions rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate.body rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate.result rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate.integrals
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real _ (leftSummandOrSelfOfSum rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate.result) (rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate.integrals[0]!.2) (leftFactorOfLastSummandOrOne rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hc t hF
  rcases hm : FieldInterpretation.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, hm] at h
  have em := (FieldInterpretation.real.toInt?_eq _ _).mp hm
  rcases hn : FieldInterpretation.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, hn] at h
  have en := (FieldInterpretation.real.toInt?_eq _ _).mp hn
  rcases hp : FieldInterpretation.real.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    trigSimp [rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, hp] at h
  have ep := (FieldInterpretation.real.toInt?_eq _ _).mp hp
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
  have u2 : FieldInterpretation.real.toInt? ((env "p" + (-1))) = some (p - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u3 : FieldInterpretation.real.toInt? ((env "n" + (-1))) = some (n - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have u4 : FieldInterpretation.real.toInt? ((env "p" + -1)) = some (p - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u5 : FieldInterpretation.real.toInt? (((env "p" + -1) + (-1))) = some (p - 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u6 : FieldInterpretation.real.toInt? ((env "p" + -2)) = some (p - 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have g1 := hc (.gt (.var "p") (.int 1)) (by simp [rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6] at g1
  have G1 : ((1):ℤ) < p := by
    change ((1):ℝ) < env "p" at g1
    rw [ep] at g1
    exact_mod_cast g1
  have g2 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)) (by simp [rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6] at g2
  have g3 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)) (by simp [rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6] at g3
  have hd := hF.self_of_nhds
  trigSimp [rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6] at hd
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
  have nd0S4 : m<0 → ((env "e" * t))≠0 := by
    intro h
    negativeDomain src0
  have od0S4 : ((env "e" * t))≠0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (nd0S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd0S4 od0S4
  have nd0S5 : (m + 1)<0 → ((env "e" * t))≠0 := by
    intro h
    negativeDomain src0
  have od0S5 : ((env "e" * t))≠0 ∨ 0 ≤ (m + 1) := by by_cases h : (m + 1)<0; exact Or.inl (nd0S5 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd0S5 od0S5
  have src1 : p<0 → (FieldInterpretation.real.fn .cosh ((env "d" * (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * ((t) ^ (n))))))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd1S2 : (p - 2)<0 → (FieldInterpretation.real.fn .cosh ((env "d" * (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * ((t) ^ (n)))))))))≠0 := by
    intro h
    negativeDomain src1
  have od1S2 : (FieldInterpretation.real.fn .cosh ((env "d" * (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * ((t) ^ (n)))))))))≠0 ∨ 0 ≤ (p - 2) := by by_cases h : (p - 2)<0; exact Or.inl (nd1S2 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd1S2 od1S2
  have nd1S3 : (p - 1)<0 → (FieldInterpretation.real.fn .cosh ((env "d" * (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * ((t) ^ (n)))))))))≠0 := by
    intro h
    negativeDomain src1
  have od1S3 : (FieldInterpretation.real.fn .cosh ((env "d" * (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * ((t) ^ (n)))))))))≠0 ∨ 0 ≤ (p - 1) := by by_cases h : (p - 1)<0; exact Or.inl (nd1S3 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd1S3 od1S3
  have nd1S4 : p<0 → (FieldInterpretation.real.fn .cosh ((env "d" * (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * ((t) ^ (n)))))))))≠0 := by
    intro h
    negativeDomain src1
  have od1S4 : (FieldInterpretation.real.fn .cosh ((env "d" * (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * ((t) ^ (n)))))))))≠0 ∨ 0 ≤ p := by by_cases h : p<0; exact Or.inl (nd1S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd1S4 od1S4
  have src2 : n<0 → (t) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd2S4 : n<0 → (t)≠0 := by
    intro h
    negativeDomain src2
  have od2S4 : (t)≠0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (nd2S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd2S4 od2S4
  have sinhDef (x : ℝ) : FieldInterpretation.real.fnDefined .sinh x := trivial
  have coshDef (x : ℝ) : FieldInterpretation.real.fnDefined .cosh x := trivial
  clear hc hF
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6, sinhDef, coshDef])
  · trigSimp [rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6, sinhDef, coshDef, derivativeExpr]
    have sM : (env "e"*t)^(m+1) = (env "e"*t)^m*(env "e"*t) := by
      apply zpow_succ_eq_zpow_mul_self
      by_cases h : m<0; exact Or.inl (dm h); exact Or.inr (by omega)
    simp only [sM]
    have weight := cast_succ_mul_zpow_succ t (n-1)
    rw [show n-1+1=n by omega, ← en] at weight
    have sP0 : (FieldInterpretation.real.fn .cosh ((env "d" * (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * ((t) ^ (n)))))))))^(p-1) = (FieldInterpretation.real.fn .cosh ((env "d" * (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * ((t) ^ (n)))))))))^(p-2)*(FieldInterpretation.real.fn .cosh ((env "d" * (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * ((t) ^ (n))))))))) := by
      simpa only [show p-2+1=p-1 by omega] using zpow_succ_eq_zpow_mul_self (FieldInterpretation.real.fn .cosh ((env "d" * (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * ((t) ^ (n))))))))) (p-2) (Or.inr (by omega))
    have sP1 : (FieldInterpretation.real.fn .cosh ((env "d" * (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * ((t) ^ (n)))))))))^p = (FieldInterpretation.real.fn .cosh ((env "d" * (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * ((t) ^ (n)))))))))^(p-1)*(FieldInterpretation.real.fn .cosh ((env "d" * (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * ((t) ^ (n))))))))) := by
      simpa only [show p-1+1=p by omega] using zpow_succ_eq_zpow_mul_self (FieldInterpretation.real.fn .cosh ((env "d" * (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * ((t) ^ (n))))))))) (p-1) (Or.inr (by omega))
    have hyp : (FieldInterpretation.real.fn .cosh ((env "d" * (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * ((t) ^ (n)))))))))^2 - (FieldInterpretation.real.fn .sinh ((env "d" * (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * ((t) ^ (n)))))))))^2 = 1 := Real.cosh_sq_sub_sinh_sq _
    simp only [sP1,sP0]
    generalize (FieldInterpretation.real.fn .cosh ((env "d" * (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * ((t) ^ (n)))))))))^(p-2) = P
    generalize (env "e"*t)^m = M
    generalize t^(n-1) = N0 at weight ⊢
    generalize t^n = N at hnlog logPos weight hyp ⊢
    have hE : env "e" ≠ 0 := by intro he; simp [he] at g3
    have hD : env "d"^2 * env "b"^2 * env "p"^2 * env "n"^2 + -(env "m"+1)^2 ≠ 0 := by intro h; apply g2; linear_combination h
    field_simp
    field_simp [hE,hD]
    clear * - weight hyp
    grobner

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

set_option maxHeartbeats 1600000 in
theorem rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerate_holds_real_integer_exponents : rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerate.Holds .real := by
  show rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy.Holds .real
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy.conditions rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy.body rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy.result
  refine antiderivative_holds_of_symbolic_derivative_on_open DerivativeLaws.real _ _ ?_
  intro env hc t hF
  rcases hm : FieldInterpretation.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy, Defined, eval, hm] at h
  have em := (FieldInterpretation.real.toInt?_eq _ _).mp hm
  rcases hn : FieldInterpretation.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy, Defined, eval, hn] at h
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
  have g0 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)) (by simp [rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at g0
  have g1 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)) (by simp [rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at g1
  have hd := hF.self_of_nhds
  trigSimp [rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at hd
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
  · trigObligation (trigSimp [rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, sinhDef, coshDef])
  · trigSimp [rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, sinhDef, coshDef, derivativeExpr]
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

theorem rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerate_holds_real : rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerate.HoldsForAllExponents .real := by
  show rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy.HoldsForAllExponents .real
  exact rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real LogDerivativeLaws.real

/-- 6.7.8 #14: closed form. -/
theorem rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (lc : LogDerivativeLaws I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy.conditions
      rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy.body rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy.result := by
  intro env hcs t hF
  simp [rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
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
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.sinh (d * (a + b * I.ln (c * P.pow x n))) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  refine ⟨by tauto, ?_⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => e * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.cosh _)
    ((((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _))).mul_const _).fun_add
    ((((K.hasDerivAt_comp_div (f := fun v => e * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.sinh _)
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

theorem rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerate_holds_real : rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerate.HoldsForAllExponents .real := by
  show rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy.HoldsForAllExponents .real
  exact rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real LogDerivativeLaws.real

/-- 6.7.8 #15: lowering `p` by 2. -/
theorem rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (lc : LogDerivativeLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopyNondegenerate.conditions
      rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopyNondegenerate.body rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopyNondegenerate.result
      rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, ⟨⟨hb2, hb3⟩, hb4⟩, hb5⟩ := hF
  obtain ⟨hi1, hl1, hn1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := lc.ln_ne _ hb3.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sinh (d * (a + b * I.ln (c * P.pow x n))))
    (p + (-2)) :=
    hb5.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sinh (d * (a + b * I.ln (c * P.pow x n))))
    (p + (-1)) :=
    hb5.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.cosh (d * (a + b * I.ln (c * P.pow x n))) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => e * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.sinh (d * (a + b * I.ln (c * P.pow v n))))
    hb5.self_of_nhds (hasDerivAt_fun_comp (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.sinh _)
    ((((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _)))).mul_const _).fun_add
    (((((K.hasDerivAt_comp_div (f := fun v => e * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.cosh _)
    ((((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.sinh (d * (a + b * I.ln (c * P.pow v n))))
    hd3.self_of_nhds (hasDerivAt_fun_comp (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.sinh _)
    ((((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _)))).mul_const _)).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.sinh (d * (a + b * I.ln (c * P.pow t n)))) (p + (-1)) = P.pow
    (I.fn UnaryOperation.sinh (d * (a + b * I.ln (c * P.pow t n)))) p /
    (I.fn UnaryOperation.sinh (d * (a + b * I.ln (c * P.pow t n)))) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb50 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb50)).symm
  have hp2 : P.pow (I.fn UnaryOperation.sinh (d * (a + b * I.ln (c * P.pow t n)))) (p + (-2)) = P.pow
    (I.fn UnaryOperation.sinh (d * (a + b * I.ln (c * P.pow t n)))) p /
    (I.fn UnaryOperation.sinh (d * (a + b * I.ln (c * P.pow t n)))) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb50 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb50)).symm
  have hp3 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hb1 hb2 hb3 hb4 hb5 hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (I.fn UnaryOperation.sinh (d * (a + b * I.ln (c * P.pow t n)))) (p + (-1)) = W1 at *
  generalize P.pow (I.fn UnaryOperation.sinh (d * (a + b * I.ln (c * P.pow t n)))) (p + (-2)) = W2 at *
  generalize P.pow (I.fn UnaryOperation.sinh (d * (a + b * I.ln (c * P.pow t n)))) p = W3 at *
  have hsc3 := fc.hsq (d * (a + b * I.ln (c * P.pow t n)))
  generalize I.fn UnaryOperation.sinh (d * (a + b * I.ln (c * P.pow t n))) = sh1 at *
  generalize I.fn UnaryOperation.cosh (d * (a + b * I.ln (c * P.pow t n))) = ch1 at *
  generalize P.pow (e * t) (m + 1) = W4 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (e * t) m = W5 at *
  generalize P.pow t n = W6 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  generalize hw1 : b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + -(m + 1) ^ 2 = w1 at *
  generalize hw2 : b ^ 2 * d ^ 2 * e * n ^ 2 * p ^ 2 + -(e * (m + 1) ^ 2) = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopyNondegenerate_holds_real : rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real LogDerivativeLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 6.7.8 #16: lowering `p` by 2. -/
theorem rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (lc : LogDerivativeLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate.conditions
      rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate.body rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate.result
      rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, ⟨⟨hb2, hb3⟩, hb4⟩, hb5⟩ := hF
  obtain ⟨hi1, hl1, hn1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := lc.ln_ne _ hb3.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.cosh (d * (a + b * I.ln (c * P.pow x n))))
    (p + (-2)) :=
    hb5.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.cosh (d * (a + b * I.ln (c * P.pow x n))))
    (p + (-1)) :=
    hb5.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.sinh (d * (a + b * I.ln (c * P.pow x n))) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => e * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.cosh (d * (a + b * I.ln (c * P.pow v n))))
    hb5.self_of_nhds (hasDerivAt_fun_comp (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.cosh _)
    ((((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _)))).mul_const _).fun_add
    (((((K.hasDerivAt_comp_div (f := fun v => e * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.sinh _)
    ((((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.cosh (d * (a + b * I.ln (c * P.pow v n))))
    hd3.self_of_nhds (hasDerivAt_fun_comp (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.cosh _)
    ((((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _)))).mul_const _)).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.cosh (d * (a + b * I.ln (c * P.pow t n)))) (p + (-1)) = P.pow
    (I.fn UnaryOperation.cosh (d * (a + b * I.ln (c * P.pow t n)))) p /
    (I.fn UnaryOperation.cosh (d * (a + b * I.ln (c * P.pow t n)))) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb50 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb50)).symm
  have hp2 : P.pow (I.fn UnaryOperation.cosh (d * (a + b * I.ln (c * P.pow t n)))) (p + (-2)) = P.pow
    (I.fn UnaryOperation.cosh (d * (a + b * I.ln (c * P.pow t n)))) p /
    (I.fn UnaryOperation.cosh (d * (a + b * I.ln (c * P.pow t n)))) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb50 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb50)).symm
  have hp3 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hb1 hb2 hb3 hb4 hb5 hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (I.fn UnaryOperation.cosh (d * (a + b * I.ln (c * P.pow t n)))) (p + (-1)) = W1 at *
  generalize P.pow (I.fn UnaryOperation.cosh (d * (a + b * I.ln (c * P.pow t n)))) (p + (-2)) = W2 at *
  generalize P.pow (I.fn UnaryOperation.cosh (d * (a + b * I.ln (c * P.pow t n)))) p = W3 at *
  have hsc3 := fc.hsq (d * (a + b * I.ln (c * P.pow t n)))
  generalize I.fn UnaryOperation.sinh (d * (a + b * I.ln (c * P.pow t n))) = sh1 at *
  generalize I.fn UnaryOperation.cosh (d * (a + b * I.ln (c * P.pow t n))) = ch1 at *
  generalize P.pow (e * t) (m + 1) = W4 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (e * t) m = W5 at *
  generalize P.pow t n = W6 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  generalize hw1 : b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + -(m + 1) ^ 2 = w1 at *
  generalize hw2 : b ^ 2 * d ^ 2 * e * n ^ 2 * p ^ 2 + -(e * (m + 1) ^ 2) = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate_holds_real : rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real LogDerivativeLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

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
