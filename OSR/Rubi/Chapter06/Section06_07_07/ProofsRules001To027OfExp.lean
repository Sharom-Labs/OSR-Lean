module

public import OSR.Rubi.Chapter06.Section06_07_07.StatedRules001To040
public import OSR.Toolkit.ExponentialBase
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.Syntax
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.Toolkit.Hyperbolic
import OSR.Toolkit.MiscellaneousHyperbolic
import OSR.Toolkit.ReductionExponent
import OSR.Toolkit.ReductionScale
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi06_07_07Rule005ExpTimesSinhPowerClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi06_07_07Rule005ExpTimesSinhPowerClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi06_07_07Rule005ExpTimesSinhPowerClosedFormNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n:5"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app1 .sinh (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app1 .ln (.var "F"))) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app1 .sinh (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.app2 .add (.var "n") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app1 .cosh (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.pow (.app1 .sinh (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.int (-1)))))
  independent := ["F", "a", "b", "c", "d", "e", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.pow (.app2 .add (.var "n") (.int 2)) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "c") (.int 2))) (.pow (.app1 .ln (.var "F")) (.int 2)))) (.int 0),
    .ne (.var "n") (.int (-1)),
    .ne (.var "n") (.int (-2)),
    .ne (.app2 .mul (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.int 0)]
  priority := 9827
  description := "RUBI 6.7.7 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n:5" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n.m#5"

end

section
open Lean.Parser.Tactic
macro_rules
| `(tactic| miscSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {K : Type} [RCLike K]

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi06_07_07Rule006ExpTimesCoshPowerClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi06_07_07Rule006ExpTimesCoshPowerClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi06_07_07Rule006ExpTimesCoshPowerClosedFormNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n:6"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app1 .cosh (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app1 .ln (.var "F"))) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app1 .cosh (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.app2 .add (.var "n") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app1 .sinh (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.pow (.app1 .cosh (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.int (-1)))))
  independent := ["F", "a", "b", "c", "d", "e", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.pow (.app2 .add (.var "n") (.int 2)) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "c") (.int 2))) (.pow (.app1 .ln (.var "F")) (.int 2)))) (.int 0),
    .ne (.var "n") (.int (-1)),
    .ne (.var "n") (.int (-2)),
    .ne (.app2 .mul (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.int 0)]
  priority := 9828
  description := "RUBI 6.7.7 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n:6" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n.m#6"

end

section
open Lean.Parser.Tactic
macro_rules
| `(tactic| miscSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {K : Type} [RCLike K]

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

theorem rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting_holds_real_integer_exponents : rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting.conditions rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting.body rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting.result rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting, Defined, eval, FieldInterpretation.real, hk_n] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have n2 : intValue? (2 * env "n") = some (2 * kn) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hfg : env "f" = env "g" := by
    have h := hc (.eq (.app2 .add (.var "f") (.app2 .mul (.int (-1)) (.var "g"))) (.int 0)) (by simp [rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting])
    simp [Condition.Holds, Defined, eval] at h; linear_combination h
  have hn0 : kn < 0 := by
    have h := hc (.gt (.int 0) (.var "n")) (by simp [rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    rw [hkn] at h
    simp [FieldInterpretation.real] at h
    first | exact_mod_cast h | exact_mod_cast h.2.2 | exact_mod_cast h.2
  have hv : ∀ w : ℝ, env "d" + env "e" * w = 2 * (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) := fun w => by ring
  have hc1 : ∀ w : ℝ, Real.cosh (env "d" + env "e" * w) = 2 * Real.cosh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) ^ 2 - 1 := by
    intro w; rw [hv, Real.cosh_two_mul]; linear_combination -Real.cosh_sq_sub_sinh_sq (env "d" * 2⁻¹ + env "e" * w * 2⁻¹)
  have hc2 : ∀ w : ℝ, Real.cosh (env "d" + env "e" * w) = 2 * Real.sinh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) ^ 2 + 1 := by
    intro w; rw [hv, Real.cosh_two_mul]; linear_combination Real.cosh_sq_sub_sinh_sq (env "d" * 2⁻¹ + env "e" * w * 2⁻¹)
  have hs1 : ∀ w : ℝ, Real.sinh (env "d" + env "e" * w) = 2 * Real.sinh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) * Real.cosh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) := by
    intro w; rw [hv, Real.sinh_two_mul]
  have hfac : ∀ w : ℝ, env "f" + env "g" * Real.cosh (env "d" + env "e" * w) = 2 * env "g" * (Real.cosh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) * Real.cosh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹)) := by
    intro w; rw [hfg, hc1]; ring
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    rcases hq : intValue? (env "c" * (env "a" + env "b" * w)) with _ | q <;>
    simp [rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting, Defined, eval, FieldInterpretation.real, i2, im1, hk_n, n2, hq] at hw ⊢
    rw [hfac] at hw
    refine ⟨hw.1, ?_⟩
    intro hk h0
    first
      | (exact (hw.2 (by omega)) (by rw [h0]; simp))
      | (exact (hw.2 (by omega)) (by rw [show (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) = 0 from h0]; simp))
      | (apply hw.2 (by omega); rw [Real.tanh_eq_sinh_div_cosh, div_eq_zero_iff] at h0
         rcases h0 with h0 | h0
         · rw [h0]; ring
         · rw [h0]; ring)
      | (apply hw.1.2 (by omega); rw [hs1]
         rw [Real.tanh_eq_sinh_div_cosh, div_eq_zero_iff] at h0
         rcases h0 with h0 | h0
         · rw [h0]; ring
         · rw [h0]; ring)
      | (apply hw.1.2 (by omega); rw [show (env "d" + env "e" * w) = 2 * (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) by ring, show (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) = 0 from (by
           rw [Real.tanh_eq_sinh_div_cosh, div_eq_zero_iff, Real.sinh_eq_zero] at h0
           rcases h0 with h0 | h0
           · exact h0
           · exact absurd h0 (Real.cosh_pos _).ne')]; ring)
      | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_n, n2] at hw ⊢
    intro hk hg
    rw [hfac, hg] at hw
    first | exact hw.2 (by omega) (by ring) | (simp at hw; omega) | (trace_state; sorry)
  · simp only [rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    rcases hq : intValue? (env "c" * (env "a" + env "b" * t)) with _ | q <;>
    simp [rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_n, n2, hq] at ht hΦ ⊢
    refine (hΦ.const_mul _).congr_deriv ?_
    rw [hfac]
    have hne := ht.2 hn0
    rw [hfac] at hne
    have hc0 : Real.cosh (env "d" * 2⁻¹ + env "e" * t * 2⁻¹) ≠ 0 := fun h => hne (by rw [h]; ring)
    rw [mul_zpow, mul_zpow, mul_zpow, show (2 : ℤ) * kn = kn + kn by ring, zpow_add₀ hc0]
    ring

theorem rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting_holds_complex_integer_exponents : rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting.conditions rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting.body rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting.result rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting, Defined, eval, FieldInterpretation.complex, hk_n] at h
  have hkn : env "n" = (kn : ℂ) := (intValue?_eq_some_iff _ _).1 hk_n
  have n2 : intValue? (2 * env "n") = some (2 * kn) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hfg : env "f" = env "g" := by
    have h := hc (.eq (.app2 .add (.var "f") (.app2 .mul (.int (-1)) (.var "g"))) (.int 0)) (by simp [rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting])
    simp [Condition.Holds, Defined, eval] at h; linear_combination h
  have hn0 : kn < 0 := by
    have h := hc (.gt (.int 0) (.var "n")) (by simp [rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    rw [hkn] at h
    simp [FieldInterpretation.complex] at h
    first | exact_mod_cast h | exact_mod_cast h.2.2 | exact_mod_cast h.2
  have hv : ∀ w : ℂ, env "d" + env "e" * w = 2 * (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) := fun w => by ring
  have hc1 : ∀ w : ℂ, Complex.cosh (env "d" + env "e" * w) = 2 * Complex.cosh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) ^ 2 - 1 := by
    intro w; rw [hv, Complex.cosh_two_mul]; linear_combination -Complex.cosh_sq_sub_sinh_sq (env "d" * 2⁻¹ + env "e" * w * 2⁻¹)
  have hc2 : ∀ w : ℂ, Complex.cosh (env "d" + env "e" * w) = 2 * Complex.sinh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) ^ 2 + 1 := by
    intro w; rw [hv, Complex.cosh_two_mul]; linear_combination Complex.cosh_sq_sub_sinh_sq (env "d" * 2⁻¹ + env "e" * w * 2⁻¹)
  have hs1 : ∀ w : ℂ, Complex.sinh (env "d" + env "e" * w) = 2 * Complex.sinh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) * Complex.cosh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) := by
    intro w; rw [hv, Complex.sinh_two_mul]
  have hfac : ∀ w : ℂ, env "f" + env "g" * Complex.cosh (env "d" + env "e" * w) = 2 * env "g" * (Complex.cosh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) * Complex.cosh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹)) := by
    intro w; rw [hfg, hc1]; ring
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    rcases hq : intValue? (env "c" * (env "a" + env "b" * w)) with _ | q <;>
    simp [rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting, Defined, eval, FieldInterpretation.complex, i2, im1, hk_n, n2, hq] at hw ⊢
    rw [hfac] at hw
    refine ⟨hw.1, ?_⟩
    intro hk h0
    first
      | (exact (hw.2 (by omega)) (by rw [h0]; simp))
      | (exact (hw.2 (by omega)) (by rw [show (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) = 0 from h0]; simp))
      | (apply hw.2 (by omega); rw [Complex.tanh_eq_sinh_div_cosh, div_eq_zero_iff] at h0
         rcases h0 with h0 | h0
         · rw [h0]; ring
         · rw [h0]; ring)
      | (apply hw.1.2 (by omega); rw [hs1]
         rw [Complex.tanh_eq_sinh_div_cosh, div_eq_zero_iff] at h0
         rcases h0 with h0 | h0
         · rw [h0]; ring
         · rw [h0]; ring)
      | (apply hw.1.2 (by omega); rw [show (env "d" + env "e" * w) = 2 * (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) by ring, show (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) = 0 from (by
           rw [Complex.tanh_eq_sinh_div_cosh, div_eq_zero_iff, Complex.sinh_eq_zero] at h0
           rcases h0 with h0 | h0
           · exact h0
           · exact absurd h0 (Complex.cosh_pos _).ne')]; ring)
      | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1, hk_n, n2] at hw ⊢
    intro hk hg
    rw [hfac, hg] at hw
    first | exact hw.2 (by omega) (by ring) | (simp at hw; omega) | (trace_state; sorry)
  · simp only [rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    rcases hq : intValue? (env "c" * (env "a" + env "b" * t)) with _ | q <;>
    simp [rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1, hk_n, n2, hq] at ht hΦ ⊢
    refine (hΦ.const_mul _).congr_deriv ?_
    rw [hfac]
    have hne := ht.2 hn0
    rw [hfac] at hne
    have hc0 : Complex.cosh (env "d" * 2⁻¹ + env "e" * t * 2⁻¹) ≠ 0 := fun h => hne (by rw [h]; ring)
    rw [mul_zpow, mul_zpow, mul_zpow, show (2 : ℤ) * kn = kn + kn by ring, zpow_add₀ hc0]
    ring

theorem rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewriting_holds_real_integer_exponents : rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewriting.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewriting.conditions rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewriting.body rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewriting.result rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewriting.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewriting, Defined, eval, FieldInterpretation.real, hk_n] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have n2 : intValue? (2 * env "n") = some (2 * kn) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hfg : env "f" = -env "g" := by
    have h := hc (.eq (.app2 .add (.var "f") (.var "g")) (.int 0)) (by simp [rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewriting])
    simp [Condition.Holds, Defined, eval] at h; linear_combination h
  have hn0 : kn < 0 := by
    have h := hc (.gt (.int 0) (.var "n")) (by simp [rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewriting])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    rw [hkn] at h
    simp [FieldInterpretation.real] at h
    first | exact_mod_cast h | exact_mod_cast h.2.2 | exact_mod_cast h.2
  have hv : ∀ w : ℝ, env "d" + env "e" * w = 2 * (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) := fun w => by ring
  have hc1 : ∀ w : ℝ, Real.cosh (env "d" + env "e" * w) = 2 * Real.cosh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) ^ 2 - 1 := by
    intro w; rw [hv, Real.cosh_two_mul]; linear_combination -Real.cosh_sq_sub_sinh_sq (env "d" * 2⁻¹ + env "e" * w * 2⁻¹)
  have hc2 : ∀ w : ℝ, Real.cosh (env "d" + env "e" * w) = 2 * Real.sinh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) ^ 2 + 1 := by
    intro w; rw [hv, Real.cosh_two_mul]; linear_combination Real.cosh_sq_sub_sinh_sq (env "d" * 2⁻¹ + env "e" * w * 2⁻¹)
  have hs1 : ∀ w : ℝ, Real.sinh (env "d" + env "e" * w) = 2 * Real.sinh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) * Real.cosh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) := by
    intro w; rw [hv, Real.sinh_two_mul]
  have hfac : ∀ w : ℝ, env "f" + env "g" * Real.cosh (env "d" + env "e" * w) = 2 * env "g" * (Real.sinh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) * Real.sinh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹)) := by
    intro w; rw [hfg, hc2]; ring
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    rcases hq : intValue? (env "c" * (env "a" + env "b" * w)) with _ | q <;>
    simp [rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewriting, Defined, eval, FieldInterpretation.real, i2, im1, hk_n, n2, hq] at hw ⊢
    rw [hfac] at hw
    refine ⟨hw.1, ?_⟩
    intro hk h0
    first
      | (exact (hw.2 (by omega)) (by rw [h0]; simp))
      | (exact (hw.2 (by omega)) (by rw [show (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) = 0 from h0]; simp))
      | (apply hw.2 (by omega); rw [Real.tanh_eq_sinh_div_cosh, div_eq_zero_iff] at h0
         rcases h0 with h0 | h0
         · rw [h0]; ring
         · rw [h0]; ring)
      | (apply hw.1.2 (by omega); rw [hs1]
         rw [Real.tanh_eq_sinh_div_cosh, div_eq_zero_iff] at h0
         rcases h0 with h0 | h0
         · rw [h0]; ring
         · rw [h0]; ring)
      | (apply hw.1.2 (by omega); rw [show (env "d" + env "e" * w) = 2 * (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) by ring, show (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) = 0 from (by
           rw [Real.tanh_eq_sinh_div_cosh, div_eq_zero_iff, Real.sinh_eq_zero] at h0
           rcases h0 with h0 | h0
           · exact h0
           · exact absurd h0 (Real.cosh_pos _).ne')]; ring)
      | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewriting, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_n, n2] at hw ⊢
    intro hk hg
    rw [hfac, hg] at hw
    first | exact hw.2 (by omega) (by ring) | (simp at hw; omega) | (trace_state; sorry)
  · simp only [rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    rcases hq : intValue? (env "c" * (env "a" + env "b" * t)) with _ | q <;>
    simp [rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewriting, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_n, n2, hq] at ht hΦ ⊢
    refine (hΦ.const_mul _).congr_deriv ?_
    rw [hfac]
    have hne := ht.2 hn0
    rw [hfac] at hne
    have hc0 : Real.sinh (env "d" * 2⁻¹ + env "e" * t * 2⁻¹) ≠ 0 := fun h => hne (by rw [h]; ring)
    rw [mul_zpow, mul_zpow, mul_zpow, show (2 : ℤ) * kn = kn + kn by ring, zpow_add₀ hc0]
    ring

theorem rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewriting_holds_complex_integer_exponents : rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewriting.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewriting.conditions rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewriting.body rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewriting.result rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewriting.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewriting, Defined, eval, FieldInterpretation.complex, hk_n] at h
  have hkn : env "n" = (kn : ℂ) := (intValue?_eq_some_iff _ _).1 hk_n
  have n2 : intValue? (2 * env "n") = some (2 * kn) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hfg : env "f" = -env "g" := by
    have h := hc (.eq (.app2 .add (.var "f") (.var "g")) (.int 0)) (by simp [rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewriting])
    simp [Condition.Holds, Defined, eval] at h; linear_combination h
  have hn0 : kn < 0 := by
    have h := hc (.gt (.int 0) (.var "n")) (by simp [rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewriting])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    rw [hkn] at h
    simp [FieldInterpretation.complex] at h
    first | exact_mod_cast h | exact_mod_cast h.2.2 | exact_mod_cast h.2
  have hv : ∀ w : ℂ, env "d" + env "e" * w = 2 * (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) := fun w => by ring
  have hc1 : ∀ w : ℂ, Complex.cosh (env "d" + env "e" * w) = 2 * Complex.cosh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) ^ 2 - 1 := by
    intro w; rw [hv, Complex.cosh_two_mul]; linear_combination -Complex.cosh_sq_sub_sinh_sq (env "d" * 2⁻¹ + env "e" * w * 2⁻¹)
  have hc2 : ∀ w : ℂ, Complex.cosh (env "d" + env "e" * w) = 2 * Complex.sinh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) ^ 2 + 1 := by
    intro w; rw [hv, Complex.cosh_two_mul]; linear_combination Complex.cosh_sq_sub_sinh_sq (env "d" * 2⁻¹ + env "e" * w * 2⁻¹)
  have hs1 : ∀ w : ℂ, Complex.sinh (env "d" + env "e" * w) = 2 * Complex.sinh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) * Complex.cosh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) := by
    intro w; rw [hv, Complex.sinh_two_mul]
  have hfac : ∀ w : ℂ, env "f" + env "g" * Complex.cosh (env "d" + env "e" * w) = 2 * env "g" * (Complex.sinh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) * Complex.sinh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹)) := by
    intro w; rw [hfg, hc2]; ring
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    rcases hq : intValue? (env "c" * (env "a" + env "b" * w)) with _ | q <;>
    simp [rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewriting, Defined, eval, FieldInterpretation.complex, i2, im1, hk_n, n2, hq] at hw ⊢
    rw [hfac] at hw
    refine ⟨hw.1, ?_⟩
    intro hk h0
    first
      | (exact (hw.2 (by omega)) (by rw [h0]; simp))
      | (exact (hw.2 (by omega)) (by rw [show (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) = 0 from h0]; simp))
      | (apply hw.2 (by omega); rw [Complex.tanh_eq_sinh_div_cosh, div_eq_zero_iff] at h0
         rcases h0 with h0 | h0
         · rw [h0]; ring
         · rw [h0]; ring)
      | (apply hw.1.2 (by omega); rw [hs1]
         rw [Complex.tanh_eq_sinh_div_cosh, div_eq_zero_iff] at h0
         rcases h0 with h0 | h0
         · rw [h0]; ring
         · rw [h0]; ring)
      | (apply hw.1.2 (by omega); rw [show (env "d" + env "e" * w) = 2 * (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) by ring, show (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) = 0 from (by
           rw [Complex.tanh_eq_sinh_div_cosh, div_eq_zero_iff, Complex.sinh_eq_zero] at h0
           rcases h0 with h0 | h0
           · exact h0
           · exact absurd h0 (Complex.cosh_pos _).ne')]; ring)
      | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewriting, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1, hk_n, n2] at hw ⊢
    intro hk hg
    rw [hfac, hg] at hw
    first | exact hw.2 (by omega) (by ring) | (simp at hw; omega) | (trace_state; sorry)
  · simp only [rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    rcases hq : intValue? (env "c" * (env "a" + env "b" * t)) with _ | q <;>
    simp [rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewriting, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1, hk_n, n2, hq] at ht hΦ ⊢
    refine (hΦ.const_mul _).congr_deriv ?_
    rw [hfac]
    have hne := ht.2 hn0
    rw [hfac] at hne
    have hc0 : Complex.sinh (env "d" * 2⁻¹ + env "e" * t * 2⁻¹) ≠ 0 := fun h => hne (by rw [h]; ring)
    rw [mul_zpow, mul_zpow, mul_zpow, show (2 : ℤ) * kn = kn + kn by ring, zpow_add₀ hc0]
    ring

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi06_07_07Rule001ExpTimesSinhClosedForm_holds_real_integer_exponents : rubi06_07_07Rule001ExpTimesSinhClosedForm.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi06_07_07Rule001ExpTimesSinhClosedForm.conditions rubi06_07_07Rule001ExpTimesSinhClosedForm.body rubi06_07_07Rule001ExpTimesSinhClosedForm.result
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hk : ∀ᶠ w in 𝓝 t, ∃ k : ℤ, intValue? (env "c" * (env "a" + env "b" * w)) = some k := hF.mono fun w hw => by
    simp only [rubi06_07_07Rule001ExpTimesSinhClosedForm, Defined] at hw
    obtain ⟨n, hn, -⟩ := hw.1.2.2
    exact ⟨n, by simpa [eval, FieldInterpretation.real] using hn⟩
  have hcb := Toolkit.slope_eq_zero_of_eventually_intValue hk
  have hlin : ∀ w : ℝ, env "c" * (env "a" + env "b" * w) = env "c" * env "a" := fun w => by
    linear_combination w * hcb
  obtain ⟨k0, hk0⟩ : ∃ k : ℤ, intValue? (env "c" * env "a") = some k := by
    have := hk.self_of_nhds; rwa [hlin] at this
  have hcd := hc _ (List.mem_singleton_self _)
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, i2, im1] at hcd
  obtain ⟨hF0, hD⟩ := hcd
  have hbc : env "b" * env "c" = 0 := by linear_combination hcb
  have hbc2 : env "b" ^ 2 * env "c" ^ 2 = 0 := by rw [← mul_pow, hbc]; ring
  have hD' := hD
  rw [hbc2] at hD
  have he : env "e" ≠ 0 := by intro h; apply hD; rw [h]; ring
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    simp [rubi06_07_07Rule001ExpTimesSinhClosedForm, Defined, eval, FieldInterpretation.real, i2, im1, hlin, hk0] at hw ⊢
    first | tauto | (simp_all; done) | (trace_state; sorry)
  · simp [rubi06_07_07Rule001ExpTimesSinhClosedForm, eval, FieldInterpretation.real, i2, im1, hlin, hk0, hbc, hbc2]
    have hu : HasDerivAt (fun v : ℝ => env "d" + env "e" * v) (env "e") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "e")).const_add (env "d")
    refine HasDerivAt.congr_deriv (by
      first
        | exact (((Real.hasDerivAt_cosh _).comp t hu).const_mul _).mul_const _
        | exact (((Real.hasDerivAt_sinh _).comp t hu).const_mul _).mul_const _) ?_
    field_simp

theorem rubi06_07_07Rule002ExpTimesCoshClosedForm_holds_real_integer_exponents : rubi06_07_07Rule002ExpTimesCoshClosedForm.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi06_07_07Rule002ExpTimesCoshClosedForm.conditions rubi06_07_07Rule002ExpTimesCoshClosedForm.body rubi06_07_07Rule002ExpTimesCoshClosedForm.result
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hk : ∀ᶠ w in 𝓝 t, ∃ k : ℤ, intValue? (env "c" * (env "a" + env "b" * w)) = some k := hF.mono fun w hw => by
    simp only [rubi06_07_07Rule002ExpTimesCoshClosedForm, Defined] at hw
    obtain ⟨n, hn, -⟩ := hw.1.2.2
    exact ⟨n, by simpa [eval, FieldInterpretation.real] using hn⟩
  have hcb := Toolkit.slope_eq_zero_of_eventually_intValue hk
  have hlin : ∀ w : ℝ, env "c" * (env "a" + env "b" * w) = env "c" * env "a" := fun w => by
    linear_combination w * hcb
  obtain ⟨k0, hk0⟩ : ∃ k : ℤ, intValue? (env "c" * env "a") = some k := by
    have := hk.self_of_nhds; rwa [hlin] at this
  have hcd := hc _ (List.mem_singleton_self _)
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, i2, im1] at hcd
  obtain ⟨hF0, hD⟩ := hcd
  have hbc : env "b" * env "c" = 0 := by linear_combination hcb
  have hbc2 : env "b" ^ 2 * env "c" ^ 2 = 0 := by rw [← mul_pow, hbc]; ring
  have hD' := hD
  rw [hbc2] at hD
  have he : env "e" ≠ 0 := by intro h; apply hD; rw [h]; ring
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    simp [rubi06_07_07Rule002ExpTimesCoshClosedForm, Defined, eval, FieldInterpretation.real, i2, im1, hlin, hk0] at hw ⊢
    first | tauto | (simp_all; done) | (trace_state; sorry)
  · simp [rubi06_07_07Rule002ExpTimesCoshClosedForm, eval, FieldInterpretation.real, i2, im1, hlin, hk0, hbc, hbc2]
    have hu : HasDerivAt (fun v : ℝ => env "d" + env "e" * v) (env "e") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "e")).const_add (env "d")
    refine HasDerivAt.congr_deriv (by
      first
        | exact (((Real.hasDerivAt_sinh _).comp t hu).const_mul _).mul_const _
        | exact (((Real.hasDerivAt_cosh _).comp t hu).const_mul _).mul_const _) ?_
    field_simp

theorem rubi06_07_07Rule003ExpTimesSinhPowerReduction_holds_real_integer_exponents : rubi06_07_07Rule003ExpTimesSinhPowerReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_07Rule003ExpTimesSinhPowerReduction.conditions rubi06_07_07Rule003ExpTimesSinhPowerReduction.body rubi06_07_07Rule003ExpTimesSinhPowerReduction.result rubi06_07_07Rule003ExpTimesSinhPowerReduction.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_07_07Rule003ExpTimesSinhPowerReduction, Defined, eval, FieldInterpretation.real, hk_n] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have n1 : intValue? (env "n" + -1) = some (kn - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n2 : intValue? (env "n" + -2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n3 : intValue? (env "n" + 1) = some (kn + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n4 : intValue? (env "n" + 2) = some (kn + 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n5 : intValue? (env "n" - 1) = some (kn - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n6 : intValue? (env "n" - 2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n7 : intValue? (env "n" + -1 * 1) = some (kn - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n8 : intValue? (env "n" + -1 * 2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hk : ∀ᶠ w in 𝓝 t, ∃ k : ℤ, intValue? (env "c" * (env "a" + env "b" * w)) = some k := hF.mono fun w hw => by
    simp only [rubi06_07_07Rule003ExpTimesSinhPowerReduction, Defined] at hw
    obtain ⟨n, hn, -⟩ := hw.1.2.2
    exact ⟨n, by simpa [eval, FieldInterpretation.real] using hn⟩
  have hcb := Toolkit.slope_eq_zero_of_eventually_intValue hk
  have hlin : ∀ w : ℝ, env "c" * (env "a" + env "b" * w) = env "c" * env "a" := fun w => by
    linear_combination w * hcb
  obtain ⟨k0, hk0⟩ : ∃ k : ℤ, intValue? (env "c" * env "a") = some k := by
    have := hk.self_of_nhds; rwa [hlin] at this
  have hbc : env "b" * env "c" = 0 := by linear_combination hcb
  have hbc2 : env "b" ^ 2 * env "c" ^ 2 = 0 := by rw [← mul_pow, hbc]; ring
  have hcd := hc _ List.mem_cons_self
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, i2, im1] at hcd
  have hcn := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, hkn] at hcn
  have hkb : 1 < kn := by exact_mod_cast hcn
  have hn0 : ¬ env "n" = 0 := by rw [hkn]; norm_cast; omega
  have hn1 : ¬ env "n" + 1 = 0 := by rw [hkn]; norm_cast; omega
  have hn2 : ¬ env "n" + 2 = 0 := by rw [hkn]; norm_cast; omega
  have hnm1 : ¬ env "n" + -1 = 0 := by rw [hkn]; norm_cast; omega
  have hcd' := hcd.2
  rw [hbc2] at hcd'
  have he : ¬ env "e" = 0 := by intro h; apply hcd'; rw [h]; ring
  have hF0 := hcd.1
  have ha1 : ¬ kn ≤ 1 := by omega
  have ha2 : ¬ kn < 1 := by omega
  have ha3 : ¬ kn < 0 := by omega
  have ha4 : ¬ kn - 2 < 0 := by omega
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_07Rule003ExpTimesSinhPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi06_07_07Rule003ExpTimesSinhPowerReduction, Defined, eval, FieldInterpretation.real, i2, im1, hk_n, n1, n2, n3, n4, n5, n6, n7, n8, hlin, hk0] at hw ⊢
    have hch : ¬ Real.cosh (env "d" + env "e" * w) = 0 := (Real.cosh_pos _).ne'
    tauto
  · filter_upwards [hF] with w hw
    simp [rubi06_07_07Rule003ExpTimesSinhPowerReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_n, n1, n2, n3, n4, n5, n6, n7, n8, hlin, hk0] at hw ⊢
    have hch : ¬ Real.cosh (env "d" + env "e" * w) = 0 := (Real.cosh_pos _).ne'
    tauto
  · simp only [rubi06_07_07Rule003ExpTimesSinhPowerReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    simp [rubi06_07_07Rule003ExpTimesSinhPowerReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_n, n1, n2, n3, n4, n5, n6, n7, n8, hlin, hk0, hbc, hbc2] at ht hΦ ⊢
    have hu : HasDerivAt (fun v : ℝ => env "d" + env "e" * v) (env "e") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "e")).const_add (env "d")
    have hS := (Real.hasDerivAt_sinh _).comp t hu
    have hC := (Real.hasDerivAt_cosh _).comp t hu
    have hP := (hasDerivAt_zpow (kn - 1) _ (Or.inr (by omega))).comp t hS
    refine HasDerivAt.congr_deriv ((((hC.const_mul _).mul hP).mul_const _).add ((hΦ.const_mul _).neg)) ?_
    simp only [Function.comp_def]
    rw [hkn]
    have r0 : (kn : ℝ) ≠ 0 := by norm_cast; omega
    have r1 : (kn : ℝ) + 1 ≠ 0 := by norm_cast; omega
    have r2 : (kn : ℝ) + -1 ≠ 0 := by norm_cast; omega
    have hr := Real.cosh_sq_sub_sinh_sq (env "d" + env "e" * t)
    have e1 : Real.sinh (env "d" + env "e" * t) ^ (kn - 1) = Real.sinh (env "d" + env "e" * t) ^ (kn - 2) * Real.sinh (env "d" + env "e" * t) := by
      rw [show kn - 1 = (kn - 2) + 1 by ring, zpow_add' (Or.inr (Or.inl (by omega))), zpow_one]
    have e2 : Real.sinh (env "d" + env "e" * t) ^ kn = Real.sinh (env "d" + env "e" * t) ^ (kn - 2) * Real.sinh (env "d" + env "e" * t) ^ 2 := by
      conv_lhs => rw [show kn = (kn - 2) + 2 by ring]
      rw [zpow_add' (Or.inr (Or.inl (by omega)))]; norm_cast
    rw [show kn - 1 - 1 = kn - 2 by ring, e1, e2]
    generalize Real.sinh (env "d" + env "e" * t) ^ (kn - 2) = P
    push_cast
    generalize Real.sinh (env "d" + env "e" * t) = S at *
    generalize Real.cosh (env "d" + env "e" * t) = C at *
    generalize env "F" ^ k0 = K
    field_simp
    linear_combination (K*P*((kn:ℝ) - 1)) * hr

theorem rubi06_07_07Rule004ExpTimesCoshPowerReduction_holds_real_integer_exponents : rubi06_07_07Rule004ExpTimesCoshPowerReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_07Rule004ExpTimesCoshPowerReduction.conditions rubi06_07_07Rule004ExpTimesCoshPowerReduction.body rubi06_07_07Rule004ExpTimesCoshPowerReduction.result rubi06_07_07Rule004ExpTimesCoshPowerReduction.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_07_07Rule004ExpTimesCoshPowerReduction, Defined, eval, FieldInterpretation.real, hk_n] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have n1 : intValue? (env "n" + -1) = some (kn - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n2 : intValue? (env "n" + -2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n3 : intValue? (env "n" + 1) = some (kn + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n4 : intValue? (env "n" + 2) = some (kn + 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n5 : intValue? (env "n" - 1) = some (kn - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n6 : intValue? (env "n" - 2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n7 : intValue? (env "n" + -1 * 1) = some (kn - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n8 : intValue? (env "n" + -1 * 2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hk : ∀ᶠ w in 𝓝 t, ∃ k : ℤ, intValue? (env "c" * (env "a" + env "b" * w)) = some k := hF.mono fun w hw => by
    simp only [rubi06_07_07Rule004ExpTimesCoshPowerReduction, Defined] at hw
    obtain ⟨n, hn, -⟩ := hw.1.2.2
    exact ⟨n, by simpa [eval, FieldInterpretation.real] using hn⟩
  have hcb := Toolkit.slope_eq_zero_of_eventually_intValue hk
  have hlin : ∀ w : ℝ, env "c" * (env "a" + env "b" * w) = env "c" * env "a" := fun w => by
    linear_combination w * hcb
  obtain ⟨k0, hk0⟩ : ∃ k : ℤ, intValue? (env "c" * env "a") = some k := by
    have := hk.self_of_nhds; rwa [hlin] at this
  have hbc : env "b" * env "c" = 0 := by linear_combination hcb
  have hbc2 : env "b" ^ 2 * env "c" ^ 2 = 0 := by rw [← mul_pow, hbc]; ring
  have hcd := hc _ List.mem_cons_self
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, i2, im1] at hcd
  have hcn := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, hkn] at hcn
  have hkb : 1 < kn := by exact_mod_cast hcn
  have hn0 : ¬ env "n" = 0 := by rw [hkn]; norm_cast; omega
  have hn1 : ¬ env "n" + 1 = 0 := by rw [hkn]; norm_cast; omega
  have hn2 : ¬ env "n" + 2 = 0 := by rw [hkn]; norm_cast; omega
  have hnm1 : ¬ env "n" + -1 = 0 := by rw [hkn]; norm_cast; omega
  have hcd' := hcd.2
  rw [hbc2] at hcd'
  have he : ¬ env "e" = 0 := by intro h; apply hcd'; rw [h]; ring
  have hF0 := hcd.1
  have ha1 : ¬ kn ≤ 1 := by omega
  have ha2 : ¬ kn < 1 := by omega
  have ha3 : ¬ kn < 0 := by omega
  have ha4 : ¬ kn - 2 < 0 := by omega
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_07Rule004ExpTimesCoshPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi06_07_07Rule004ExpTimesCoshPowerReduction, Defined, eval, FieldInterpretation.real, i2, im1, hk_n, n1, n2, n3, n4, n5, n6, n7, n8, hlin, hk0] at hw ⊢
    have hch : ¬ Real.cosh (env "d" + env "e" * w) = 0 := (Real.cosh_pos _).ne'
    tauto
  · filter_upwards [hF] with w hw
    simp [rubi06_07_07Rule004ExpTimesCoshPowerReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_n, n1, n2, n3, n4, n5, n6, n7, n8, hlin, hk0] at hw ⊢
    have hch : ¬ Real.cosh (env "d" + env "e" * w) = 0 := (Real.cosh_pos _).ne'
    tauto
  · simp only [rubi06_07_07Rule004ExpTimesCoshPowerReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    simp [rubi06_07_07Rule004ExpTimesCoshPowerReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_n, n1, n2, n3, n4, n5, n6, n7, n8, hlin, hk0, hbc, hbc2] at ht hΦ ⊢
    have hu : HasDerivAt (fun v : ℝ => env "d" + env "e" * v) (env "e") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "e")).const_add (env "d")
    have hS := (Real.hasDerivAt_sinh _).comp t hu
    have hC := (Real.hasDerivAt_cosh _).comp t hu
    have hB : Real.cosh (env "d" + env "e" * t) ≠ 0 := (Real.cosh_pos _).ne'
    have hP := (hasDerivAt_zpow (kn - 1) _ (Or.inr (by omega))).comp t hC
    refine HasDerivAt.congr_deriv ((((hS.const_mul _).mul hP).mul_const _).add (hΦ.const_mul _)) ?_
    simp only [Function.comp_def]
    rw [hkn]
    have r0 : (kn : ℝ) ≠ 0 := by norm_cast; omega
    have r1 : (kn : ℝ) + 1 ≠ 0 := by norm_cast; omega
    have r2 : (kn : ℝ) + -1 ≠ 0 := by norm_cast; omega
    have hr := Real.cosh_sq_sub_sinh_sq (env "d" + env "e" * t)
    simp only [zpow_sub₀ hB, zpow_add₀ hB, zpow_neg, zpow_one, zpow_ofNat]
    have hP0 : Real.cosh (env "d" + env "e" * t) ^ kn ≠ 0 := zpow_ne_zero _ hB
    generalize Real.cosh (env "d" + env "e" * t) ^ kn = P at *
    push_cast
    generalize Real.sinh (env "d" + env "e" * t) = S at *
    generalize Real.cosh (env "d" + env "e" * t) = C at *
    generalize env "F" ^ k0 = K
    field_simp
    linear_combination (-K*((kn:ℝ) - 1)) * hr

theorem rubi06_07_07Rule007ExpTimesSinhPowerReduction_holds_real_integer_exponents : rubi06_07_07Rule007ExpTimesSinhPowerReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_07Rule007ExpTimesSinhPowerReduction.conditions rubi06_07_07Rule007ExpTimesSinhPowerReduction.body rubi06_07_07Rule007ExpTimesSinhPowerReduction.result rubi06_07_07Rule007ExpTimesSinhPowerReduction.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_07_07Rule007ExpTimesSinhPowerReduction, Defined, eval, FieldInterpretation.real, hk_n] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have n1 : intValue? (env "n" + -1) = some (kn - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n2 : intValue? (env "n" + -2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n3 : intValue? (env "n" + 1) = some (kn + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n4 : intValue? (env "n" + 2) = some (kn + 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n5 : intValue? (env "n" - 1) = some (kn - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n6 : intValue? (env "n" - 2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n7 : intValue? (env "n" + -1 * 1) = some (kn - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n8 : intValue? (env "n" + -1 * 2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hk : ∀ᶠ w in 𝓝 t, ∃ k : ℤ, intValue? (env "c" * (env "a" + env "b" * w)) = some k := hF.mono fun w hw => by
    simp only [rubi06_07_07Rule007ExpTimesSinhPowerReduction, Defined] at hw
    obtain ⟨n, hn, -⟩ := hw.1.2.2
    exact ⟨n, by simpa [eval, FieldInterpretation.real] using hn⟩
  have hcb := Toolkit.slope_eq_zero_of_eventually_intValue hk
  have hlin : ∀ w : ℝ, env "c" * (env "a" + env "b" * w) = env "c" * env "a" := fun w => by
    linear_combination w * hcb
  obtain ⟨k0, hk0⟩ : ∃ k : ℤ, intValue? (env "c" * env "a") = some k := by
    have := hk.self_of_nhds; rwa [hlin] at this
  have hbc : env "b" * env "c" = 0 := by linear_combination hcb
  have hbc2 : env "b" ^ 2 * env "c" ^ 2 = 0 := by rw [← mul_pow, hbc]; ring
  have hcd := hc _ List.mem_cons_self
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, i2, im1] at hcd
  have hcn := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, hkn] at hcn
  have hkb : kn < -1 := by exact_mod_cast hcn
  have hcm := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, hkn] at hcm
  have hk2 : kn ≠ -2 := by intro h; apply hcm; rw [h]; norm_num
  have hn0 : ¬ env "n" = 0 := by rw [hkn]; norm_cast; omega
  have hn1 : ¬ env "n" + 1 = 0 := by rw [hkn]; norm_cast; omega
  have hn2 : ¬ env "n" + 2 = 0 := by rw [hkn]; norm_cast; omega
  have hnm1 : ¬ env "n" + -1 = 0 := by rw [hkn]; norm_cast; omega
  have hnm2 : ¬ env "n" + -2 = 0 := by rw [hkn]; norm_cast; omega
  have hcd' := hcd.2
  rw [hbc2] at hcd'
  have he : ¬ env "e" = 0 := by intro h; apply hcd'; rw [h]; ring
  have hF0 := hcd.1
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_07Rule007ExpTimesSinhPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi06_07_07Rule007ExpTimesSinhPowerReduction, Defined, eval, FieldInterpretation.real, i2, im1, hk_n, n1, n2, n3, n4, n5, n6, n7, n8, hlin, hk0] at hw ⊢
    have hu0 : ¬ (env "d" + env "e" * w) = 0 := hw.2 (by omega)
    have hch : ¬ Real.cosh (env "d" + env "e" * w) = 0 := (Real.cosh_pos _).ne'
    tauto
  · filter_upwards [hF] with w hw
    simp [rubi06_07_07Rule007ExpTimesSinhPowerReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_n, n1, n2, n3, n4, n5, n6, n7, n8, hlin, hk0] at hw ⊢
    have hu0 : ¬ (env "d" + env "e" * w) = 0 := hw.2 (by omega)
    have hch : ¬ Real.cosh (env "d" + env "e" * w) = 0 := (Real.cosh_pos _).ne'
    tauto
  · simp only [rubi06_07_07Rule007ExpTimesSinhPowerReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    simp [rubi06_07_07Rule007ExpTimesSinhPowerReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_n, n1, n2, n3, n4, n5, n6, n7, n8, hlin, hk0, hbc, hbc2] at ht hΦ ⊢
    have hu : HasDerivAt (fun v : ℝ => env "d" + env "e" * v) (env "e") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "e")).const_add (env "d")
    have hS := (Real.hasDerivAt_sinh _).comp t hu
    have hC := (Real.hasDerivAt_cosh _).comp t hu
    have hB : Real.sinh (env "d" + env "e" * t) ≠ 0 := by intro h; rw [Real.sinh_eq_zero] at h; exact ht.2 (by omega) h
    have hP := (hasDerivAt_zpow (kn + 1) _ (Or.inl hB)).comp t hS
    refine HasDerivAt.congr_deriv ((((hC.const_mul _).mul hP).mul_const _).add ((hΦ.const_mul _).neg)) ?_
    simp only [Function.comp_def]
    rw [hkn]
    have r0 : (kn : ℝ) ≠ 0 := by norm_cast; omega
    have r1 : (kn : ℝ) + 1 ≠ 0 := by norm_cast; omega
    have r2 : (kn : ℝ) + -1 ≠ 0 := by norm_cast; omega
    have r3 : (kn : ℝ) + 2 ≠ 0 := by norm_cast; omega
    have hr := Real.cosh_sq_sub_sinh_sq (env "d" + env "e" * t)
    simp only [zpow_sub₀ hB, zpow_add₀ hB, zpow_neg, zpow_one, zpow_ofNat]
    have hP0 : Real.sinh (env "d" + env "e" * t) ^ kn ≠ 0 := zpow_ne_zero _ hB
    generalize Real.sinh (env "d" + env "e" * t) ^ kn = P at *
    push_cast
    generalize Real.sinh (env "d" + env "e" * t) = S at *
    generalize Real.cosh (env "d" + env "e" * t) = C at *
    generalize env "F" ^ k0 = K
    field_simp
    linear_combination (K*((kn:ℝ) + 1)) * hr

end

section
open OSR OSR.Calculus Filter Topology

theorem rubi06_07_07Rule001ExpTimesSinhClosedForm_holds_complex_integer_exponents : rubi06_07_07Rule001ExpTimesSinhClosedForm.Holds .complex := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.complex "x" rubi06_07_07Rule001ExpTimesSinhClosedForm.conditions rubi06_07_07Rule001ExpTimesSinhClosedForm.body rubi06_07_07Rule001ExpTimesSinhClosedForm.result
  intro env hc t hF
  have i2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hk : ∀ᶠ w in 𝓝 t, ∃ k : ℤ, intValue? (env "c" * (env "a" + env "b" * w)) = some k := hF.mono fun w hw => by
    simp only [rubi06_07_07Rule001ExpTimesSinhClosedForm, Defined] at hw
    obtain ⟨n, hn, -⟩ := hw.1.2.2
    exact ⟨n, by simpa [eval, FieldInterpretation.complex] using hn⟩
  have hcb := Toolkit.slope_zero_of_eventually_integer hk
  have hlin : ∀ w : ℂ, env "c" * (env "a" + env "b" * w) = env "c" * env "a" := fun w => by
    linear_combination w * hcb
  obtain ⟨k0, hk0⟩ : ∃ k : ℤ, intValue? (env "c" * env "a") = some k := by
    have := hk.self_of_nhds; rwa [hlin] at this
  have hcd := hc _ (List.mem_singleton_self _)
  simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, i2] at hcd
  obtain ⟨hF0, hD⟩ := hcd
  have hbc : env "b" * env "c" = 0 := by linear_combination hcb
  have hbc2 : env "b" ^ 2 * env "c" ^ 2 = 0 := by rw [← mul_pow, hbc]; ring
  have hD' := hD
  rw [hbc2] at hD
  have he : env "e" ≠ 0 := by intro h; apply hD; rw [h]; ring
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    simp [rubi06_07_07Rule001ExpTimesSinhClosedForm, Defined, eval, FieldInterpretation.complex, i2, im1, hlin, hk0] at hw ⊢
    tauto
  · simp [rubi06_07_07Rule001ExpTimesSinhClosedForm, eval, FieldInterpretation.complex, i2, im1, hlin, hk0, hbc, hbc2]
    have hu : HasDerivAt (fun v : ℂ => env "d" + env "e" * v) (env "e") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "e")).const_add (env "d")
    refine HasDerivAt.congr_deriv (by
      exact (((Complex.hasDerivAt_cosh _).comp t hu).const_mul _).mul_const _) ?_
    field_simp

theorem rubi06_07_07Rule002ExpTimesCoshClosedForm_holds_complex_integer_exponents : rubi06_07_07Rule002ExpTimesCoshClosedForm.Holds .complex := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.complex "x" rubi06_07_07Rule002ExpTimesCoshClosedForm.conditions rubi06_07_07Rule002ExpTimesCoshClosedForm.body rubi06_07_07Rule002ExpTimesCoshClosedForm.result
  intro env hc t hF
  have i2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hk : ∀ᶠ w in 𝓝 t, ∃ k : ℤ, intValue? (env "c" * (env "a" + env "b" * w)) = some k := hF.mono fun w hw => by
    simp only [rubi06_07_07Rule002ExpTimesCoshClosedForm, Defined] at hw
    obtain ⟨n, hn, -⟩ := hw.1.2.2
    exact ⟨n, by simpa [eval, FieldInterpretation.complex] using hn⟩
  have hcb := Toolkit.slope_zero_of_eventually_integer hk
  have hlin : ∀ w : ℂ, env "c" * (env "a" + env "b" * w) = env "c" * env "a" := fun w => by
    linear_combination w * hcb
  obtain ⟨k0, hk0⟩ : ∃ k : ℤ, intValue? (env "c" * env "a") = some k := by
    have := hk.self_of_nhds; rwa [hlin] at this
  have hcd := hc _ (List.mem_singleton_self _)
  simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, i2] at hcd
  obtain ⟨hF0, hD⟩ := hcd
  have hbc : env "b" * env "c" = 0 := by linear_combination hcb
  have hbc2 : env "b" ^ 2 * env "c" ^ 2 = 0 := by rw [← mul_pow, hbc]; ring
  have hD' := hD
  rw [hbc2] at hD
  have he : env "e" ≠ 0 := by intro h; apply hD; rw [h]; ring
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    simp [rubi06_07_07Rule002ExpTimesCoshClosedForm, Defined, eval, FieldInterpretation.complex, i2, im1, hlin, hk0] at hw ⊢
    tauto
  · simp [rubi06_07_07Rule002ExpTimesCoshClosedForm, eval, FieldInterpretation.complex, i2, im1, hlin, hk0, hbc, hbc2]
    have hu : HasDerivAt (fun v : ℂ => env "d" + env "e" * v) (env "e") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "e")).const_add (env "d")
    refine HasDerivAt.congr_deriv (by
      exact (((Complex.hasDerivAt_sinh _).comp t hu).const_mul _).mul_const _) ?_
    field_simp

theorem rubi06_07_07Rule003ExpTimesSinhPowerReduction_holds_complex_integer_exponents : rubi06_07_07Rule003ExpTimesSinhPowerReduction.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_07_07Rule003ExpTimesSinhPowerReduction.conditions rubi06_07_07Rule003ExpTimesSinhPowerReduction.body rubi06_07_07Rule003ExpTimesSinhPowerReduction.result rubi06_07_07Rule003ExpTimesSinhPowerReduction.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_07_07Rule003ExpTimesSinhPowerReduction, Defined, eval, FieldInterpretation.complex, hk_n] at h
  have hkn : env "n" = (kn : ℂ) := (intValue?_eq_some_iff _ _).1 hk_n
  have n1 : intValue? (env "n" + -1) = some (kn - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n2 : intValue? (env "n" + -2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hk : ∀ᶠ w in 𝓝 t, ∃ k : ℤ, intValue? (env "c" * (env "a" + env "b" * w)) = some k := hF.mono fun w hw => by
    simp only [rubi06_07_07Rule003ExpTimesSinhPowerReduction, Defined] at hw
    obtain ⟨n, hn, -⟩ := hw.1.2.2
    exact ⟨n, by simpa [eval, FieldInterpretation.complex] using hn⟩
  have hcb := Toolkit.slope_zero_of_eventually_integer hk
  have hlin : ∀ w : ℂ, env "c" * (env "a" + env "b" * w) = env "c" * env "a" := fun w => by
    linear_combination w * hcb
  obtain ⟨k0, hk0⟩ : ∃ k : ℤ, intValue? (env "c" * env "a") = some k := by
    have := hk.self_of_nhds; rwa [hlin] at this
  have hbc : env "b" * env "c" = 0 := by linear_combination hcb
  have hbc2 : env "b" ^ 2 * env "c" ^ 2 = 0 := by rw [← mul_pow, hbc]; ring
  have hcd := hc _ List.mem_cons_self
  simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, i2] at hcd
  have hcn := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, hkn] at hcn
  have hkb : 1 < kn := by exact_mod_cast hcn
  have hn0 : ¬ env "n" = 0 := by rw [hkn]; norm_cast; omega
  have hn1 : ¬ env "n" + 1 = 0 := by rw [hkn]; norm_cast; omega
  have hn2 : ¬ env "n" + 2 = 0 := by rw [hkn]; norm_cast; omega
  have hnm1 : ¬ env "n" + -1 = 0 := by rw [hkn]; norm_cast; omega
  have hcd' := hcd.2
  rw [hbc2] at hcd'
  have he : ¬ env "e" = 0 := by intro h; apply hcd'; rw [h]; ring
  have hF0 := hcd.1
  have ha1 : ¬ kn ≤ 1 := by omega
  have ha2 : ¬ kn < 1 := by omega
  have ha3 : ¬ kn < 0 := by omega
  have ha4 : ¬ kn - 2 < 0 := by omega
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_07Rule003ExpTimesSinhPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi06_07_07Rule003ExpTimesSinhPowerReduction, Defined, eval, FieldInterpretation.complex, hk_n, n2, hlin, hk0] at hw ⊢
    tauto
  · filter_upwards [hF] with w hw
    simp [rubi06_07_07Rule003ExpTimesSinhPowerReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1, hk_n, n1, hlin, hk0] at hw ⊢
    tauto
  · simp only [rubi06_07_07Rule003ExpTimesSinhPowerReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    simp [rubi06_07_07Rule003ExpTimesSinhPowerReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1, hk_n, n1, n2, hlin, hk0, hbc, hbc2] at ht hΦ ⊢
    have hu : HasDerivAt (fun v : ℂ => env "d" + env "e" * v) (env "e") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "e")).const_add (env "d")
    have hS := (Complex.hasDerivAt_sinh _).comp t hu
    have hC := (Complex.hasDerivAt_cosh _).comp t hu
    have hP := (hasDerivAt_zpow (kn - 1) _ (Or.inr (by omega))).comp t hS
    refine HasDerivAt.congr_deriv ((((hC.const_mul _).mul hP).mul_const _).add ((hΦ.const_mul _).neg)) ?_
    simp only [Function.comp_def]
    rw [hkn]
    have r0 : (kn : ℂ) ≠ 0 := by norm_cast; omega
    have r1 : (kn : ℂ) + 1 ≠ 0 := by norm_cast; omega
    have r2 : (kn : ℂ) + -1 ≠ 0 := by norm_cast; omega
    have hr := Complex.cosh_sq_sub_sinh_sq (env "d" + env "e" * t)
    have e1 : Complex.sinh (env "d" + env "e" * t) ^ (kn - 1) = Complex.sinh (env "d" + env "e" * t) ^ (kn - 2) * Complex.sinh (env "d" + env "e" * t) := by
      rw [show kn - 1 = (kn - 2) + 1 by ring, zpow_add' (Or.inr (Or.inl (by omega))), zpow_one]
    have e2 : Complex.sinh (env "d" + env "e" * t) ^ kn = Complex.sinh (env "d" + env "e" * t) ^ (kn - 2) * Complex.sinh (env "d" + env "e" * t) ^ 2 := by
      conv_lhs => rw [show kn = (kn - 2) + 2 by ring]
      rw [zpow_add' (Or.inr (Or.inl (by omega)))]; norm_cast
    rw [show kn - 1 - 1 = kn - 2 by ring, e1, e2]
    generalize Complex.sinh (env "d" + env "e" * t) ^ (kn - 2) = P
    push_cast
    generalize Complex.sinh (env "d" + env "e" * t) = S at *
    generalize Complex.cosh (env "d" + env "e" * t) = C at *
    generalize env "F" ^ k0 = K
    field_simp
    linear_combination (K*P*((kn:ℂ) - 1)) * hr

theorem rubi06_07_07Rule004ExpTimesCoshPowerReduction_holds_complex_integer_exponents : rubi06_07_07Rule004ExpTimesCoshPowerReduction.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_07_07Rule004ExpTimesCoshPowerReduction.conditions rubi06_07_07Rule004ExpTimesCoshPowerReduction.body rubi06_07_07Rule004ExpTimesCoshPowerReduction.result rubi06_07_07Rule004ExpTimesCoshPowerReduction.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_07_07Rule004ExpTimesCoshPowerReduction, Defined, eval, FieldInterpretation.complex, hk_n] at h
  have hkn : env "n" = (kn : ℂ) := (intValue?_eq_some_iff _ _).1 hk_n
  have n1 : intValue? (env "n" + -1) = some (kn - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n2 : intValue? (env "n" + -2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hk : ∀ᶠ w in 𝓝 t, ∃ k : ℤ, intValue? (env "c" * (env "a" + env "b" * w)) = some k := hF.mono fun w hw => by
    simp only [rubi06_07_07Rule004ExpTimesCoshPowerReduction, Defined] at hw
    obtain ⟨n, hn, -⟩ := hw.1.2.2
    exact ⟨n, by simpa [eval, FieldInterpretation.complex] using hn⟩
  have hcb := Toolkit.slope_zero_of_eventually_integer hk
  have hlin : ∀ w : ℂ, env "c" * (env "a" + env "b" * w) = env "c" * env "a" := fun w => by
    linear_combination w * hcb
  obtain ⟨k0, hk0⟩ : ∃ k : ℤ, intValue? (env "c" * env "a") = some k := by
    have := hk.self_of_nhds; rwa [hlin] at this
  have hbc : env "b" * env "c" = 0 := by linear_combination hcb
  have hbc2 : env "b" ^ 2 * env "c" ^ 2 = 0 := by rw [← mul_pow, hbc]; ring
  have hcd := hc _ List.mem_cons_self
  simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, i2] at hcd
  have hcn := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, hkn] at hcn
  have hkb : 1 < kn := by exact_mod_cast hcn
  have hn0 : ¬ env "n" = 0 := by rw [hkn]; norm_cast; omega
  have hn1 : ¬ env "n" + 1 = 0 := by rw [hkn]; norm_cast; omega
  have hn2 : ¬ env "n" + 2 = 0 := by rw [hkn]; norm_cast; omega
  have hnm1 : ¬ env "n" + -1 = 0 := by rw [hkn]; norm_cast; omega
  have hcd' := hcd.2
  rw [hbc2] at hcd'
  have he : ¬ env "e" = 0 := by intro h; apply hcd'; rw [h]; ring
  have hF0 := hcd.1
  have ha1 : ¬ kn ≤ 1 := by omega
  have ha2 : ¬ kn < 1 := by omega
  have ha3 : ¬ kn < 0 := by omega
  have ha4 : ¬ kn - 2 < 0 := by omega
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_07Rule004ExpTimesCoshPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi06_07_07Rule004ExpTimesCoshPowerReduction, Defined, eval, FieldInterpretation.complex, hk_n, n2, hlin, hk0] at hw ⊢
    tauto
  · filter_upwards [hF] with w hw
    simp [rubi06_07_07Rule004ExpTimesCoshPowerReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1, hk_n, n1, hlin, hk0] at hw ⊢
    tauto
  · simp only [rubi06_07_07Rule004ExpTimesCoshPowerReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    simp [rubi06_07_07Rule004ExpTimesCoshPowerReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1, hk_n, n1, n2, hlin, hk0, hbc, hbc2] at ht hΦ ⊢
    have hu : HasDerivAt (fun v : ℂ => env "d" + env "e" * v) (env "e") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "e")).const_add (env "d")
    have hS := (Complex.hasDerivAt_sinh _).comp t hu
    have hC := (Complex.hasDerivAt_cosh _).comp t hu
    have hP := (hasDerivAt_zpow (kn - 1) _ (Or.inr (by omega))).comp t hC
    refine HasDerivAt.congr_deriv ((((hS.const_mul _).mul hP).mul_const _).add (hΦ.const_mul _)) ?_
    simp only [Function.comp_def]
    rw [hkn]
    have r0 : (kn : ℂ) ≠ 0 := by norm_cast; omega
    have r1 : (kn : ℂ) + 1 ≠ 0 := by norm_cast; omega
    have r2 : (kn : ℂ) + -1 ≠ 0 := by norm_cast; omega
    have hr := Complex.cosh_sq_sub_sinh_sq (env "d" + env "e" * t)
    have e1 : Complex.cosh (env "d" + env "e" * t) ^ (kn - 1) = Complex.cosh (env "d" + env "e" * t) ^ (kn - 2) * Complex.cosh (env "d" + env "e" * t) := by
      rw [show kn - 1 = (kn - 2) + 1 by ring, zpow_add' (Or.inr (Or.inl (by omega))), zpow_one]
    have e2 : Complex.cosh (env "d" + env "e" * t) ^ kn = Complex.cosh (env "d" + env "e" * t) ^ (kn - 2) * Complex.cosh (env "d" + env "e" * t) ^ 2 := by
      conv_lhs => rw [show kn = (kn - 2) + 2 by ring]
      rw [zpow_add' (Or.inr (Or.inl (by omega)))]; norm_cast
    rw [show kn - 1 - 1 = kn - 2 by ring, e1, e2]
    generalize Complex.cosh (env "d" + env "e" * t) ^ (kn - 2) = P
    push_cast
    generalize Complex.sinh (env "d" + env "e" * t) = S at *
    generalize Complex.cosh (env "d" + env "e" * t) = C at *
    generalize env "F" ^ k0 = K
    field_simp
    linear_combination (-K*P*((kn:ℂ) - 1)) * hr

theorem rubi06_07_07Rule007ExpTimesSinhPowerReduction_holds_complex_integer_exponents : rubi06_07_07Rule007ExpTimesSinhPowerReduction.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_07_07Rule007ExpTimesSinhPowerReduction.conditions rubi06_07_07Rule007ExpTimesSinhPowerReduction.body rubi06_07_07Rule007ExpTimesSinhPowerReduction.result rubi06_07_07Rule007ExpTimesSinhPowerReduction.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_07_07Rule007ExpTimesSinhPowerReduction, Defined, eval, FieldInterpretation.complex, hk_n] at h
  have hkn : env "n" = (kn : ℂ) := (intValue?_eq_some_iff _ _).1 hk_n
  have n3 : intValue? (env "n" + 1) = some (kn + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n4 : intValue? (env "n" + 2) = some (kn + 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hk : ∀ᶠ w in 𝓝 t, ∃ k : ℤ, intValue? (env "c" * (env "a" + env "b" * w)) = some k := hF.mono fun w hw => by
    simp only [rubi06_07_07Rule007ExpTimesSinhPowerReduction, Defined] at hw
    obtain ⟨n, hn, -⟩ := hw.1.2.2
    exact ⟨n, by simpa [eval, FieldInterpretation.complex] using hn⟩
  have hcb := Toolkit.slope_zero_of_eventually_integer hk
  have hlin : ∀ w : ℂ, env "c" * (env "a" + env "b" * w) = env "c" * env "a" := fun w => by
    linear_combination w * hcb
  obtain ⟨k0, hk0⟩ : ∃ k : ℤ, intValue? (env "c" * env "a") = some k := by
    have := hk.self_of_nhds; rwa [hlin] at this
  have hbc : env "b" * env "c" = 0 := by linear_combination hcb
  have hbc2 : env "b" ^ 2 * env "c" ^ 2 = 0 := by rw [← mul_pow, hbc]; ring
  have hcd := hc _ List.mem_cons_self
  simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, i2] at hcd
  have hcn := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, hkn] at hcn
  have hkb : kn < -1 := by exact_mod_cast hcn
  have hcm := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp [Condition.Holds, Defined, eval, hkn] at hcm
  have hk2 : kn ≠ -2 := by intro h; apply hcm; rw [h]; norm_num
  have hn0 : ¬ env "n" = 0 := by rw [hkn]; norm_cast; omega
  have hn1 : ¬ env "n" + 1 = 0 := by rw [hkn]; norm_cast; omega
  have hn2 : ¬ env "n" + 2 = 0 := by rw [hkn]; norm_cast; omega
  have hnm1 : ¬ env "n" + -1 = 0 := by rw [hkn]; norm_cast; omega
  have hnm2 : ¬ env "n" + -2 = 0 := by rw [hkn]; norm_cast; omega
  have hcd' := hcd.2
  rw [hbc2] at hcd'
  have he : ¬ env "e" = 0 := by intro h; apply hcd'; rw [h]; ring
  have hF0 := hcd.1
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_07Rule007ExpTimesSinhPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi06_07_07Rule007ExpTimesSinhPowerReduction, Defined, eval, FieldInterpretation.complex, hk_n, n4, hlin, hk0] at hw ⊢
    have hu0 : Complex.sinh (env "d" + env "e" * w) ≠ 0 := hw.2 (by omega)
    tauto
  · filter_upwards [hF] with w hw
    simp [rubi06_07_07Rule007ExpTimesSinhPowerReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1, hk_n, n3, n4, hlin, hk0] at hw ⊢
    have hu0 : Complex.sinh (env "d" + env "e" * w) ≠ 0 := hw.2 (by omega)
    tauto
  · simp only [rubi06_07_07Rule007ExpTimesSinhPowerReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    simp [rubi06_07_07Rule007ExpTimesSinhPowerReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1, hk_n, n3, n4, hlin, hk0, hbc, hbc2] at ht hΦ ⊢
    have hu : HasDerivAt (fun v : ℂ => env "d" + env "e" * v) (env "e") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "e")).const_add (env "d")
    have hS := (Complex.hasDerivAt_sinh _).comp t hu
    have hC := (Complex.hasDerivAt_cosh _).comp t hu
    have hB : Complex.sinh (env "d" + env "e" * t) ≠ 0 := ht.2 (by omega)
    have hP := (hasDerivAt_zpow (kn + 1) _ (Or.inl hB)).comp t hS
    refine HasDerivAt.congr_deriv ((((hC.const_mul _).mul hP).mul_const _).add ((hΦ.const_mul _).neg)) ?_
    simp only [Function.comp_def]
    rw [hkn]
    have r0 : (kn : ℂ) ≠ 0 := by norm_cast; omega
    have r1 : (kn : ℂ) + 1 ≠ 0 := by norm_cast; omega
    have r2 : (kn : ℂ) + -1 ≠ 0 := by norm_cast; omega
    have r3 : (kn : ℂ) + 2 ≠ 0 := by norm_cast; omega
    have hr := Complex.cosh_sq_sub_sinh_sq (env "d" + env "e" * t)
    simp only [zpow_sub₀ hB, zpow_add₀ hB, zpow_ofNat]
    have hP0 : Complex.sinh (env "d" + env "e" * t) ^ kn ≠ 0 := zpow_ne_zero _ hB
    generalize Complex.sinh (env "d" + env "e" * t) ^ kn = P at *
    push_cast
    generalize Complex.sinh (env "d" + env "e" * t) = S at *
    generalize Complex.cosh (env "d" + env "e" * t) = C at *
    generalize env "F" ^ k0 = K
    field_simp
    linear_combination (K*((kn:ℂ) + 1)) * hr

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus

/-- `rubi677r8` with the condition `e ≠ 0`. -/
def rubi06_07_07Rule008ExpTimesCoshPowerReductionNondegenerate : CalculusRule :=
  { rubi06_07_07Rule008ExpTimesCoshPowerReduction with
    id := rubi06_07_07Rule008ExpTimesCoshPowerReduction.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.pow (.app2 .add (.var "n") (.int 2)) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "c") (.int 2))) (.pow (.app1 .ln (.var "F")) (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "n"),
    .ne (.var "n") (.int (-2))] ++ [.ne (.var "e") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 6.7.7 #8: raising `n` by 2. -/
theorem rubi06_07_07Rule008ExpTimesCoshPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule008ExpTimesCoshPowerReductionNondegenerate.conditions
      rubi06_07_07Rule008ExpTimesCoshPowerReductionNondegenerate.body
        rubi06_07_07Rule008ExpTimesCoshPowerReductionNondegenerate.result
      rubi06_07_07Rule008ExpTimesCoshPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi06_07_07Rule008ExpTimesCoshPowerReductionNondegenerate, rubi06_07_07Rule008ExpTimesCoshPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨⟨hlf1, hn1⟩, hl1, hn2, hn3⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.cosh (d + e * x)) (n + 2) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.cosh (d + e * x)) (n + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.sinh (d + e * x) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  have hg1 : ¬e ^ 2 = 0 := by grind
  have hg2 : ¬n + 1 = 0 := by grind
  have hg3 : ¬n + 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.cosh (d + e * v)) hd1.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cosh _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_add (((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sinh _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.cosh (d + e * v)) hd2.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cosh _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.cosh (d + e * t)) (n + 2) = P.pow (I.fn UnaryOperation.cosh (d + e * t)) n *
    (I.fn UnaryOperation.cosh (d + e * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 2 (by push_cast; ring)
  have hp2 : P.pow (I.fn UnaryOperation.cosh (d + e * t)) (n + 1) = P.pow (I.fn UnaryOperation.cosh (d + e * t)) n *
    (I.fn UnaryOperation.cosh (d + e * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 hp1 hp2
  generalize P.pow (I.fn UnaryOperation.cosh (d + e * t)) (n + 2) = W1 at *
  generalize P.pow (I.fn UnaryOperation.cosh (d + e * t)) (n + 1) = W2 at *
  generalize P.pow (I.fn UnaryOperation.cosh (d + e * t)) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.hsq (d + e * t)
  generalize I.fn UnaryOperation.sinh (d + e * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (d + e * t) = ch1 at *
  generalize I.ln F = ln1 at *
  generalize hw1 : e ^ 2 * (n + 2) ^ 2 + -(b ^ 2 * c ^ 2 * I.ln (F) ^ 2) = w1 at *
  generalize hw2 : n + 1 = w2 at *
  generalize hw3 : n + 2 = w3 at *
  field_simp
  subst hw1 hw2 hw3
  grind

theorem rubi06_07_07Rule008ExpTimesCoshPowerReductionNondegenerate_holds_real : rubi06_07_07Rule008ExpTimesCoshPowerReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi06_07_07Rule008ExpTimesCoshPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi06_07_07Rule008ExpTimesCoshPowerReductionNondegenerate_holds_complex : rubi06_07_07Rule008ExpTimesCoshPowerReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi06_07_07Rule008ExpTimesCoshPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi677r15` with the condition `e ≠ 0`. -/
def rubi06_07_07Rule015ExpTimesSechPowerClosedFormNondegenerate : CalculusRule :=
  { rubi06_07_07Rule015ExpTimesSechPowerClosedForm with
    id := rubi06_07_07Rule015ExpTimesSechPowerClosedForm.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.pow (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "c") (.int 2))) (.pow (.app1 .ln (.var "F")) (.int 2)))) (.int 0),
    .ne (.var "n") (.int 1),
    .ne (.var "n") (.int 2)] ++ [.ne (.var "e") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 6.7.7 #15: closed form. -/
theorem rubi06_07_07Rule015ExpTimesSechPowerClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi06_07_07Rule015ExpTimesSechPowerClosedFormNondegenerate.conditions
      rubi06_07_07Rule015ExpTimesSechPowerClosedFormNondegenerate.body
        rubi06_07_07Rule015ExpTimesSechPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi06_07_07Rule015ExpTimesSechPowerClosedFormNondegenerate, rubi06_07_07Rule015ExpTimesSechPowerClosedForm, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨⟨hlf1, he1⟩, hn1, hn2, hn3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.sech_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sech (d + e * x)) (n + (-2)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sech (d + e * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.sinh (d + e * x) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  have hg1 : ¬e ^ 2 = 0 := by grind
  have hg2 : ¬n + -1 = 0 := by grind
  have hg3 : ¬n + -2 = 0 := by grind
  refine ⟨by tauto, ?_⟩
  refine (((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.sech (d + e * v)) hd1.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (Toolkit.hasDerivAt_fieldInterpretation_sech fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_add ((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.sech (d + e * v)) hd2.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (Toolkit.hasDerivAt_fieldInterpretation_sech fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).fun_mul (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sinh _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.sech (d + e * t)) (n + (-2)) = P.pow (I.fn UnaryOperation.sech (d + e * t)) n /
    (I.fn UnaryOperation.sech (d + e * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (I.fn UnaryOperation.sech (d + e * t)) (n + (-1)) = P.pow (I.fn UnaryOperation.sech (d + e * t)) n /
    (I.fn UnaryOperation.sech (d + e * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 hp1 hp2
  simp only [fc.sech_eq] at *
  generalize P.pow ((I.fn UnaryOperation.cosh (d + e * t))⁻¹) (n + (-2)) = W1 at *
  generalize P.pow ((I.fn UnaryOperation.cosh (d + e * t))⁻¹) (n + (-1)) = W2 at *
  generalize P.pow ((I.fn UnaryOperation.cosh (d + e * t))⁻¹) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.hsq (d + e * t)
  generalize I.fn UnaryOperation.sinh (d + e * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (d + e * t) = ch1 at *
  generalize I.ln F = ln1 at *
  have hbc_ch1 : ch1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : n + -1 = w1 at *
  generalize hw2 : n + -2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi06_07_07Rule015ExpTimesSechPowerClosedFormNondegenerate_holds_real : rubi06_07_07Rule015ExpTimesSechPowerClosedFormNondegenerate.HoldsForAllExponents
  .real :=
  rubi06_07_07Rule015ExpTimesSechPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real

theorem rubi06_07_07Rule015ExpTimesSechPowerClosedFormNondegenerate_holds_complex : rubi06_07_07Rule015ExpTimesSechPowerClosedFormNondegenerate.HoldsForAllExponents
  .complex :=
  rubi06_07_07Rule015ExpTimesSechPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex

end

section
open OSR OSR.Calculus

/-- `rubi677r16` with the condition `e ≠ 0`. -/
def rubi06_07_07Rule016ExpTimesCschPowerClosedFormNondegenerate : CalculusRule :=
  { rubi06_07_07Rule016ExpTimesCschPowerClosedForm with
    id := rubi06_07_07Rule016ExpTimesCschPowerClosedForm.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.pow (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "c") (.int 2))) (.pow (.app1 .ln (.var "F")) (.int 2)))) (.int 0),
    .ne (.var "n") (.int 1),
    .ne (.var "n") (.int 2)] ++ [.ne (.var "e") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 6.7.7 #16: closed form. -/
theorem rubi06_07_07Rule016ExpTimesCschPowerClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi06_07_07Rule016ExpTimesCschPowerClosedFormNondegenerate.conditions
      rubi06_07_07Rule016ExpTimesCschPowerClosedFormNondegenerate.body
        rubi06_07_07Rule016ExpTimesCschPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi06_07_07Rule016ExpTimesCschPowerClosedFormNondegenerate, rubi06_07_07Rule016ExpTimesCschPowerClosedForm, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨⟨hlf1, he1⟩, hn1, hn2, hn3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.csch_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.csch (d + e * x)) (n + (-2)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.csch (d + e * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.cosh (d + e * x) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  have hg1 : ¬e ^ 2 = 0 := by grind
  have hg2 : ¬n + -1 = 0 := by grind
  have hg3 : ¬n + -2 = 0 := by grind
  refine ⟨by tauto, ?_⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.csch (d + e * v)) hd1.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (Toolkit.hasDerivAt_fieldInterpretation_csch fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg).fun_add (((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v))
    (al.const_base F _ hlf1) ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.csch (d + e * v)) hd2.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (Toolkit.hasDerivAt_fieldInterpretation_csch fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).fun_mul (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cosh _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.csch (d + e * t)) (n + (-2)) = P.pow (I.fn UnaryOperation.csch (d + e * t)) n /
    (I.fn UnaryOperation.csch (d + e * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (I.fn UnaryOperation.csch (d + e * t)) (n + (-1)) = P.pow (I.fn UnaryOperation.csch (d + e * t)) n /
    (I.fn UnaryOperation.csch (d + e * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 hp1 hp2
  simp only [fc.csch_eq] at *
  generalize P.pow ((I.fn UnaryOperation.sinh (d + e * t))⁻¹) (n + (-2)) = W1 at *
  generalize P.pow ((I.fn UnaryOperation.sinh (d + e * t))⁻¹) (n + (-1)) = W2 at *
  generalize P.pow ((I.fn UnaryOperation.sinh (d + e * t))⁻¹) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.hsq (d + e * t)
  generalize I.fn UnaryOperation.sinh (d + e * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (d + e * t) = ch1 at *
  generalize I.ln F = ln1 at *
  have hbc_sh1 : sh1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : n + -1 = w1 at *
  generalize hw2 : n + -2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi06_07_07Rule016ExpTimesCschPowerClosedFormNondegenerate_holds_real : rubi06_07_07Rule016ExpTimesCschPowerClosedFormNondegenerate.HoldsForAllExponents
  .real :=
  rubi06_07_07Rule016ExpTimesCschPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real

theorem rubi06_07_07Rule016ExpTimesCschPowerClosedFormNondegenerate_holds_complex : rubi06_07_07Rule016ExpTimesCschPowerClosedFormNondegenerate.HoldsForAllExponents
  .complex :=
  rubi06_07_07Rule016ExpTimesCschPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex

end

section
open OSR OSR.Calculus

/-- `rubi677r17` with the condition `e ≠ 0`. -/
def rubi06_07_07Rule017ExpTimesSechPowerReductionNondegenerate : CalculusRule :=
  { rubi06_07_07Rule017ExpTimesSechPowerReduction with
    id := rubi06_07_07Rule017ExpTimesSechPowerReduction.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.pow (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "c") (.int 2))) (.pow (.app1 .ln (.var "F")) (.int 2)))) (.int 0),
    .gt (.var "n") (.int 1),
    .ne (.var "n") (.int 2)] ++ [.ne (.var "e") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 6.7.7 #17: lowering `n` by 2. -/
theorem rubi06_07_07Rule017ExpTimesSechPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule017ExpTimesSechPowerReductionNondegenerate.conditions
      rubi06_07_07Rule017ExpTimesSechPowerReductionNondegenerate.body
        rubi06_07_07Rule017ExpTimesSechPowerReductionNondegenerate.result
      rubi06_07_07Rule017ExpTimesSechPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi06_07_07Rule017ExpTimesSechPowerReductionNondegenerate, rubi06_07_07Rule017ExpTimesSechPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨⟨hlf1, hn1⟩, hl1, hn2, hn3⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.sech_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sech (d + e * x)) (n + (-2)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sech (d + e * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.sinh (d + e * x) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  have hg1 : ¬e ^ 2 = 0 := by grind
  have hg2 : ¬n + -1 = 0 := by grind
  have hg3 : ¬n + -2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.sech (d + e * v)) hd1.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (Toolkit.hasDerivAt_fieldInterpretation_sech fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_add ((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.sech (d + e * v)) hd2.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (Toolkit.hasDerivAt_fieldInterpretation_sech fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).fun_mul (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sinh _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _)).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.sech (d + e * t)) (n + (-2)) = P.pow (I.fn UnaryOperation.sech (d + e * t)) n /
    (I.fn UnaryOperation.sech (d + e * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (I.fn UnaryOperation.sech (d + e * t)) (n + (-1)) = P.pow (I.fn UnaryOperation.sech (d + e * t)) n /
    (I.fn UnaryOperation.sech (d + e * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 hp1 hp2
  simp only [fc.sech_eq] at *
  generalize P.pow ((I.fn UnaryOperation.cosh (d + e * t))⁻¹) (n + (-2)) = W1 at *
  generalize P.pow ((I.fn UnaryOperation.cosh (d + e * t))⁻¹) (n + (-1)) = W2 at *
  generalize P.pow ((I.fn UnaryOperation.cosh (d + e * t))⁻¹) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.hsq (d + e * t)
  generalize I.fn UnaryOperation.sinh (d + e * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (d + e * t) = ch1 at *
  generalize I.ln F = ln1 at *
  have hbc_ch1 : ch1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : e ^ 2 * (n + -2) ^ 2 + -(b ^ 2 * c ^ 2 * I.ln (F) ^ 2) = w1 at *
  generalize hw2 : n + -1 = w2 at *
  generalize hw3 : n + -2 = w3 at *
  field_simp
  subst hw1 hw2 hw3
  grind

theorem rubi06_07_07Rule017ExpTimesSechPowerReductionNondegenerate_holds_real : rubi06_07_07Rule017ExpTimesSechPowerReductionNondegenerate.HoldsForAllExponents
  .real :=
  rubi06_07_07Rule017ExpTimesSechPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi06_07_07Rule017ExpTimesSechPowerReductionNondegenerate_holds_complex : rubi06_07_07Rule017ExpTimesSechPowerReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi06_07_07Rule017ExpTimesSechPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi677r18` with the condition `e ≠ 0`. -/
def rubi06_07_07Rule018ExpTimesCschPowerReductionNondegenerate : CalculusRule :=
  { rubi06_07_07Rule018ExpTimesCschPowerReduction with
    id := rubi06_07_07Rule018ExpTimesCschPowerReduction.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.pow (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "c") (.int 2))) (.pow (.app1 .ln (.var "F")) (.int 2)))) (.int 0),
    .gt (.var "n") (.int 1),
    .ne (.var "n") (.int 2)] ++ [.ne (.var "e") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 6.7.7 #18: lowering `n` by 2. -/
theorem rubi06_07_07Rule018ExpTimesCschPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule018ExpTimesCschPowerReductionNondegenerate.conditions
      rubi06_07_07Rule018ExpTimesCschPowerReductionNondegenerate.body
        rubi06_07_07Rule018ExpTimesCschPowerReductionNondegenerate.result
      rubi06_07_07Rule018ExpTimesCschPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi06_07_07Rule018ExpTimesCschPowerReductionNondegenerate, rubi06_07_07Rule018ExpTimesCschPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨⟨hlf1, hn1⟩, hl1, hn2, hn3⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.csch_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.csch (d + e * x)) (n + (-2)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.csch (d + e * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.cosh (d + e * x) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  have hg1 : ¬e ^ 2 = 0 := by grind
  have hg2 : ¬n + -1 = 0 := by grind
  have hg3 : ¬n + -2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.csch (d + e * v)) hd1.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (Toolkit.hasDerivAt_fieldInterpretation_csch fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg).fun_add (((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v))
    (al.const_base F _ hlf1) ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.csch (d + e * v)) hd2.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (Toolkit.hasDerivAt_fieldInterpretation_csch fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).fun_mul (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cosh _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_neg)).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.csch (d + e * t)) (n + (-2)) = P.pow (I.fn UnaryOperation.csch (d + e * t)) n /
    (I.fn UnaryOperation.csch (d + e * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (I.fn UnaryOperation.csch (d + e * t)) (n + (-1)) = P.pow (I.fn UnaryOperation.csch (d + e * t)) n /
    (I.fn UnaryOperation.csch (d + e * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 hp1 hp2
  simp only [fc.csch_eq] at *
  generalize P.pow ((I.fn UnaryOperation.sinh (d + e * t))⁻¹) (n + (-2)) = W1 at *
  generalize P.pow ((I.fn UnaryOperation.sinh (d + e * t))⁻¹) (n + (-1)) = W2 at *
  generalize P.pow ((I.fn UnaryOperation.sinh (d + e * t))⁻¹) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.hsq (d + e * t)
  generalize I.fn UnaryOperation.sinh (d + e * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (d + e * t) = ch1 at *
  generalize I.ln F = ln1 at *
  have hbc_sh1 : sh1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : e ^ 2 * (n + -2) ^ 2 + -(b ^ 2 * c ^ 2 * I.ln (F) ^ 2) = w1 at *
  generalize hw2 : n + -1 = w2 at *
  generalize hw3 : n + -2 = w3 at *
  field_simp
  subst hw1 hw2 hw3
  grind

theorem rubi06_07_07Rule018ExpTimesCschPowerReductionNondegenerate_holds_real : rubi06_07_07Rule018ExpTimesCschPowerReductionNondegenerate.HoldsForAllExponents
  .real :=
  rubi06_07_07Rule018ExpTimesCschPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi06_07_07Rule018ExpTimesCschPowerReductionNondegenerate_holds_complex : rubi06_07_07Rule018ExpTimesCschPowerReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi06_07_07Rule018ExpTimesCschPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem Section06_07_07.complex_sinh_one_ne_zero : Complex.sinh 1 ≠ 0 := by
  have h : Complex.sinh 1 = ((Real.sinh 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [h]
  exact_mod_cast (Real.sinh_pos_iff.2 one_pos).ne'

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 6.7.7 #24: a half-angle formula, with an integer power. -/
theorem rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting.conditions
      rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting.body rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting.result
      rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting.integrals := by
  intro env hcs t hF
  simp [rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, -, hb2⟩ := hF
  obtain ⟨he1, ⟨k, hk⟩, -⟩ := hcs
  have hk := (I.toInt?_eq _ _).1 hk
  subst hk
  have hs (x : 𝕜) : f + g * I.fn .cosh (d + e * x) = 2 * g * I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 := by
    have h1 := (fc.cosh_two_mul_and_sinh_two_mul (d + e * x) (d * 2⁻¹ + e * x * 2⁻¹) (by field_simp)).1
    have h2 := fc.hsq (d * 2⁻¹ + e * x * 2⁻¹)
    rw [h1]
    linear_combination he1 - 2 * g * h2
  simp only [hs] at hb2 ⊢
  have hC (x : 𝕜) (h : P.powDefined (2 * g * I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) ^ 2) k) :
      g ≠ 0 ∧ I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) ≠ 0 := by
    have h0 := K.ne_zero _ _ h
    constructor <;> intro h1 <;> simp [h1] at h0
  obtain ⟨hg, hC0⟩ := hC t hb2.self_of_nhds
  have e2 : 2 * (k : 𝕜) = ((2 * k : ℤ) : 𝕜) := by push_cast; ring
  refine ⟨⟨hb1, Filter.Eventually.of_forall fun _ => fc.cosh_def _,
    hb2.mono fun x h => e2 ▸ K.int_defined _ _ (hC x h).2⟩,
    fun Φ h1 => ⟨⟨K.int_defined _ _ two_ne_zero, K.int_defined _ _ hg⟩, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [e2]
  simp only [K.pow_int]
  rw [mul_zpow, mul_zpow, zpow_mul, zpow_ofNat]
  ring

theorem rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting_holds_real : rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting.HoldsForAllExponents .real :=
  rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting_holds_complex : rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting.HoldsForAllExponents .complex :=
  rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- 6.7.7 #25: a half-angle formula, with an integer power. -/
theorem rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewriting.conditions
      rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewriting.body rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewriting.result
      rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewriting.integrals := by
  intro env hcs t hF
  simp [rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, -, hb2⟩ := hF
  obtain ⟨he1, ⟨k, hk⟩, -⟩ := hcs
  have hk := (I.toInt?_eq _ _).1 hk
  subst hk
  have hs (x : 𝕜) : f + g * I.fn .cosh (d + e * x) = 2 * g * I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 := by
    have h1 := (fc.cosh_two_mul_and_sinh_two_mul (d + e * x) (d * 2⁻¹ + e * x * 2⁻¹) (by field_simp)).1
    have h2 := fc.hsq (d * 2⁻¹ + e * x * 2⁻¹)
    rw [h1]
    linear_combination he1
  simp only [hs] at hb2 ⊢
  have hC (x : 𝕜) (h : P.powDefined (2 * g * I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹) ^ 2) k) :
      g ≠ 0 ∧ I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹) ≠ 0 := by
    have h0 := K.ne_zero _ _ h
    constructor <;> intro h1 <;> simp [h1] at h0
  obtain ⟨hg, hC0⟩ := hC t hb2.self_of_nhds
  have e2 : 2 * (k : 𝕜) = ((2 * k : ℤ) : 𝕜) := by push_cast; ring
  refine ⟨⟨hb1, Filter.Eventually.of_forall fun _ => fc.sinh_def _,
    hb2.mono fun x h => e2 ▸ K.int_defined _ _ (hC x h).2⟩,
    fun Φ h1 => ⟨⟨K.int_defined _ _ two_ne_zero, K.int_defined _ _ hg⟩, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [e2]
  simp only [K.pow_int]
  rw [mul_zpow, mul_zpow, zpow_mul, zpow_ofNat]
  ring

theorem rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewriting_holds_real : rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewriting.HoldsForAllExponents .real :=
  rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewriting_holds_complex : rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewriting.HoldsForAllExponents .complex :=
  rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

omit [CharZero 𝕜] in
/-- 6.7.7 #1: closed form. -/
theorem rubi06_07_07Rule001ExpTimesSinhClosedForm_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi06_07_07Rule001ExpTimesSinhClosedForm.conditions
      rubi06_07_07Rule001ExpTimesSinhClosedForm.body rubi06_07_07Rule001ExpTimesSinhClosedForm.result := by
  intro env hcs t hF
  simp [rubi06_07_07Rule001ExpTimesSinhClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hlf1, hn1⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.cosh (d + e * x) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  refine ⟨by tauto, ?_⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sinh _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).mul_const _).fun_neg).fun_add ((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v))
    (al.const_base F _ hlf1) ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul
    _)).const_mul _).fun_mul (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cosh _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _)).congr_deriv ?_
  clear hb1 hb2
  generalize P.pow F (c * (a + b * t)) = W1 at *
  have hsc1 := fc.hsq (d + e * t)
  generalize I.fn UnaryOperation.sinh (d + e * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (d + e * t) = ch1 at *
  generalize I.ln F = ln1 at *
  generalize hw1 : e ^ 2 + -(b ^ 2 * c ^ 2 * I.ln (F) ^ 2) = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi06_07_07Rule001ExpTimesSinhClosedForm_holds_real : rubi06_07_07Rule001ExpTimesSinhClosedForm.HoldsForAllExponents .real :=
  rubi06_07_07Rule001ExpTimesSinhClosedForm_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real

theorem rubi06_07_07Rule001ExpTimesSinhClosedForm_holds_complex : rubi06_07_07Rule001ExpTimesSinhClosedForm.HoldsForAllExponents .complex :=
  rubi06_07_07Rule001ExpTimesSinhClosedForm_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex

omit [CharZero 𝕜] in
/-- 6.7.7 #2: closed form. -/
theorem rubi06_07_07Rule002ExpTimesCoshClosedForm_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi06_07_07Rule002ExpTimesCoshClosedForm.conditions
      rubi06_07_07Rule002ExpTimesCoshClosedForm.body rubi06_07_07Rule002ExpTimesCoshClosedForm.result := by
  intro env hcs t hF
  simp [rubi06_07_07Rule002ExpTimesCoshClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hlf1, hn1⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.sinh (d + e * x) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  refine ⟨by tauto, ?_⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cosh _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).mul_const _).fun_neg).fun_add ((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v))
    (al.const_base F _ hlf1) ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul
    _)).const_mul _).fun_mul (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sinh _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _)).congr_deriv ?_
  clear hb1 hb2
  generalize P.pow F (c * (a + b * t)) = W1 at *
  have hsc1 := fc.hsq (d + e * t)
  generalize I.fn UnaryOperation.sinh (d + e * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (d + e * t) = ch1 at *
  generalize I.ln F = ln1 at *
  generalize hw1 : e ^ 2 + -(b ^ 2 * c ^ 2 * I.ln (F) ^ 2) = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi06_07_07Rule002ExpTimesCoshClosedForm_holds_real : rubi06_07_07Rule002ExpTimesCoshClosedForm.HoldsForAllExponents .real :=
  rubi06_07_07Rule002ExpTimesCoshClosedForm_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real

theorem rubi06_07_07Rule002ExpTimesCoshClosedForm_holds_complex : rubi06_07_07Rule002ExpTimesCoshClosedForm.HoldsForAllExponents .complex :=
  rubi06_07_07Rule002ExpTimesCoshClosedForm_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex

/-- 6.7.7 #3: lowering `n` by 2. -/
theorem rubi06_07_07Rule003ExpTimesSinhPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule003ExpTimesSinhPowerReduction.conditions
      rubi06_07_07Rule003ExpTimesSinhPowerReduction.body rubi06_07_07Rule003ExpTimesSinhPowerReduction.result
      rubi06_07_07Rule003ExpTimesSinhPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi06_07_07Rule003ExpTimesSinhPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨⟨hlf1, hn1⟩, hl1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sinh (d + e * x)) (n + (-2)) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sinh (d + e * x)) (n + (-1)) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.cosh (d + e * x) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.sinh (d + e * v)) hb3.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sinh _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg).fun_add (((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v))
    (al.const_base F _ hlf1) ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul
    _)).const_mul _).fun_mul (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cosh _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.sinh (d + e * v)) hd2.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sinh _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _)).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.sinh (d + e * t)) (n + (-1)) = P.pow (I.fn UnaryOperation.sinh (d + e * t)) n /
    (I.fn UnaryOperation.sinh (d + e * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb30 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb30)).symm
  have hp2 : P.pow (I.fn UnaryOperation.sinh (d + e * t)) (n + (-2)) = P.pow (I.fn UnaryOperation.sinh (d + e * t)) n /
    (I.fn UnaryOperation.sinh (d + e * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb30 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb30)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hd1 hd2 h1 hp1 hp2
  generalize P.pow (I.fn UnaryOperation.sinh (d + e * t)) (n + (-1)) = W1 at *
  generalize P.pow (I.fn UnaryOperation.sinh (d + e * t)) (n + (-2)) = W2 at *
  generalize P.pow (I.fn UnaryOperation.sinh (d + e * t)) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.hsq (d + e * t)
  generalize I.fn UnaryOperation.sinh (d + e * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (d + e * t) = ch1 at *
  generalize I.ln F = ln1 at *
  generalize hw1 : e ^ 2 * n ^ 2 + -(b ^ 2 * c ^ 2 * I.ln (F) ^ 2) = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi06_07_07Rule003ExpTimesSinhPowerReduction_holds_real : rubi06_07_07Rule003ExpTimesSinhPowerReduction.HoldsForAllExponents .real :=
  rubi06_07_07Rule003ExpTimesSinhPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi06_07_07Rule003ExpTimesSinhPowerReduction_holds_complex : rubi06_07_07Rule003ExpTimesSinhPowerReduction.HoldsForAllExponents .complex :=
  rubi06_07_07Rule003ExpTimesSinhPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 6.7.7 #4: lowering `n` by 2. -/
theorem rubi06_07_07Rule004ExpTimesCoshPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule004ExpTimesCoshPowerReduction.conditions
      rubi06_07_07Rule004ExpTimesCoshPowerReduction.body rubi06_07_07Rule004ExpTimesCoshPowerReduction.result
      rubi06_07_07Rule004ExpTimesCoshPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi06_07_07Rule004ExpTimesCoshPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨⟨hlf1, hn1⟩, hl1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.cosh (d + e * x)) (n + (-2)) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.cosh (d + e * x)) (n + (-1)) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.sinh (d + e * x) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.cosh (d + e * v)) hb3.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cosh _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg).fun_add (((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v))
    (al.const_base F _ hlf1) ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul
    _)).const_mul _).fun_mul (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sinh _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.cosh (d + e * v)) hd2.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cosh _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.cosh (d + e * t)) (n + (-1)) = P.pow (I.fn UnaryOperation.cosh (d + e * t)) n /
    (I.fn UnaryOperation.cosh (d + e * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb30 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb30)).symm
  have hp2 : P.pow (I.fn UnaryOperation.cosh (d + e * t)) (n + (-2)) = P.pow (I.fn UnaryOperation.cosh (d + e * t)) n /
    (I.fn UnaryOperation.cosh (d + e * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb30 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb30)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hd1 hd2 h1 hp1 hp2
  generalize P.pow (I.fn UnaryOperation.cosh (d + e * t)) (n + (-1)) = W1 at *
  generalize P.pow (I.fn UnaryOperation.cosh (d + e * t)) (n + (-2)) = W2 at *
  generalize P.pow (I.fn UnaryOperation.cosh (d + e * t)) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.hsq (d + e * t)
  generalize I.fn UnaryOperation.sinh (d + e * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (d + e * t) = ch1 at *
  generalize I.ln F = ln1 at *
  generalize hw1 : e ^ 2 * n ^ 2 + -(b ^ 2 * c ^ 2 * I.ln (F) ^ 2) = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi06_07_07Rule004ExpTimesCoshPowerReduction_holds_real : rubi06_07_07Rule004ExpTimesCoshPowerReduction.HoldsForAllExponents .real :=
  rubi06_07_07Rule004ExpTimesCoshPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi06_07_07Rule004ExpTimesCoshPowerReduction_holds_complex : rubi06_07_07Rule004ExpTimesCoshPowerReduction.HoldsForAllExponents .complex :=
  rubi06_07_07Rule004ExpTimesCoshPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 6.7.7 #5: closed form. -/
theorem rubi06_07_07Rule005ExpTimesSinhPowerClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi06_07_07Rule005ExpTimesSinhPowerClosedFormNondegenerate.conditions
      rubi06_07_07Rule005ExpTimesSinhPowerClosedFormNondegenerate.body rubi06_07_07Rule005ExpTimesSinhPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi06_07_07Rule005ExpTimesSinhPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨⟨hlf1, he1⟩, hn1, hn2, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sinh (d + e * x)) (n + 2) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sinh (d + e * x)) (n + 1) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.cosh (d + e * x) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  have hg1 : ¬e = 0 := by grind
  refine ⟨by tauto, ?_⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.sinh (d + e * v)) hd1.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sinh _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg).fun_add ((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v))
    (al.const_base F _ hlf1) ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cosh _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.sinh (d + e * v)) hd2.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sinh _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.sinh (d + e * t)) (n + 2) = P.pow (I.fn UnaryOperation.sinh (d + e * t)) n *
    (I.fn UnaryOperation.sinh (d + e * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 2 (by push_cast; ring)
  have hp2 : P.pow (I.fn UnaryOperation.sinh (d + e * t)) (n + 1) = P.pow (I.fn UnaryOperation.sinh (d + e * t)) n *
    (I.fn UnaryOperation.sinh (d + e * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hd1 hd2 hp1 hp2
  generalize P.pow (I.fn UnaryOperation.sinh (d + e * t)) (n + 2) = W1 at *
  generalize P.pow (I.fn UnaryOperation.sinh (d + e * t)) (n + 1) = W2 at *
  generalize P.pow (I.fn UnaryOperation.sinh (d + e * t)) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.hsq (d + e * t)
  generalize I.fn UnaryOperation.sinh (d + e * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (d + e * t) = ch1 at *
  generalize I.ln F = ln1 at *
  generalize hw1 : n + 1 = w1 at *
  generalize hw2 : n + 2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi06_07_07Rule005ExpTimesSinhPowerClosedFormNondegenerate_holds_real : rubi06_07_07Rule005ExpTimesSinhPowerClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi06_07_07Rule005ExpTimesSinhPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real

theorem rubi06_07_07Rule005ExpTimesSinhPowerClosedFormNondegenerate_holds_complex : rubi06_07_07Rule005ExpTimesSinhPowerClosedFormNondegenerate.HoldsForAllExponents .complex :=
  rubi06_07_07Rule005ExpTimesSinhPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex

/-- 6.7.7 #6: closed form. -/
theorem rubi06_07_07Rule006ExpTimesCoshPowerClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi06_07_07Rule006ExpTimesCoshPowerClosedFormNondegenerate.conditions
      rubi06_07_07Rule006ExpTimesCoshPowerClosedFormNondegenerate.body rubi06_07_07Rule006ExpTimesCoshPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi06_07_07Rule006ExpTimesCoshPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨⟨hlf1, he1⟩, hn1, hn2, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.cosh (d + e * x)) (n + 2) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.cosh (d + e * x)) (n + 1) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.sinh (d + e * x) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  have hg1 : ¬e = 0 := by grind
  refine ⟨by tauto, ?_⟩
  refine (((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.cosh (d + e * v)) hd1.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cosh _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_add (((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sinh _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.cosh (d + e * v)) hd2.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cosh _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.cosh (d + e * t)) (n + 2) = P.pow (I.fn UnaryOperation.cosh (d + e * t)) n *
    (I.fn UnaryOperation.cosh (d + e * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 2 (by push_cast; ring)
  have hp2 : P.pow (I.fn UnaryOperation.cosh (d + e * t)) (n + 1) = P.pow (I.fn UnaryOperation.cosh (d + e * t)) n *
    (I.fn UnaryOperation.cosh (d + e * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hd1 hd2 hp1 hp2
  generalize P.pow (I.fn UnaryOperation.cosh (d + e * t)) (n + 2) = W1 at *
  generalize P.pow (I.fn UnaryOperation.cosh (d + e * t)) (n + 1) = W2 at *
  generalize P.pow (I.fn UnaryOperation.cosh (d + e * t)) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.hsq (d + e * t)
  generalize I.fn UnaryOperation.sinh (d + e * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (d + e * t) = ch1 at *
  generalize I.ln F = ln1 at *
  generalize hw1 : n + 1 = w1 at *
  generalize hw2 : n + 2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi06_07_07Rule006ExpTimesCoshPowerClosedFormNondegenerate_holds_real : rubi06_07_07Rule006ExpTimesCoshPowerClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi06_07_07Rule006ExpTimesCoshPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real

theorem rubi06_07_07Rule006ExpTimesCoshPowerClosedFormNondegenerate_holds_complex : rubi06_07_07Rule006ExpTimesCoshPowerClosedFormNondegenerate.HoldsForAllExponents .complex :=
  rubi06_07_07Rule006ExpTimesCoshPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex

omit [CharZero 𝕜] in
/-- With `e = 0` the result of 6.7.7 #7 divides by zero, while the integrand can be defined. -/
theorem rubi06_07_07Rule007ExpTimesSinhPowerReduction_not_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
  (env : String → 𝕜)
    (hcs : ∀ c ∈ rubi06_07_07Rule007ExpTimesSinhPowerReduction.conditions, ConditionHoldsWithPowers I P env c) (he : env "e" = 0)
    (hF : ∀ᶠ v in 𝓝 (0 : 𝕜), DefinedWithPowers I P (Function.update env "x" v)
      rubi06_07_07Rule007ExpTimesSinhPowerReduction.body) :
    ¬ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule007ExpTimesSinhPowerReduction.conditions
      rubi06_07_07Rule007ExpTimesSinhPowerReduction.body rubi06_07_07Rule007ExpTimesSinhPowerReduction.result
      rubi06_07_07Rule007ExpTimesSinhPowerReduction.integrals := by
  intro h
  have h0 : ¬P.powDefined (0 : 𝕜) (-1) := fun h => K.ne_zero _ _ h rfl
  have h1 := ((h env hcs 0 hF).2 (fun _ v => evalWithPowers I P (Function.update env "x" 0)
    (rubi06_07_07Rule007ExpTimesSinhPowerReduction.integrals.map Prod.snd).head! * v) (by
      intro i hi
      simp only [rubi06_07_07Rule007ExpTimesSinhPowerReduction, List.mem_singleton] at hi
      subst hi
      simpa [rubi06_07_07Rule007ExpTimesSinhPowerReduction] using (hasDerivAt_id' (0 : 𝕜)).const_mul
        _)).1.self_of_nhds
  simp [rubi06_07_07Rule007ExpTimesSinhPowerReduction, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, he, h0] at h1

/-- 6.7.7 #7 fails at `F = 2`, `b = c = 1`, `d = 1`, `n = -3`, `a = e = 0`: the result divides by
`e`. -/
theorem rubi06_07_07Rule007ExpTimesSinhPowerReduction_not_holds_real : ¬rubi06_07_07Rule007ExpTimesSinhPowerReduction.HoldsForAllExponents .real := by
  let env : String → ℝ := fun s => if s = "F" then 2 else if s = "b" ∨ s = "c" then 1 else
    if s = "d" then 1 else if s = "n" then -3 else 0
  refine rubi06_07_07Rule007ExpTimesSinhPowerReduction_not_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real env ?_ (by simp [env]) ?_
  · have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    simp [rubi06_07_07Rule007ExpTimesSinhPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real, env, hl]
    norm_num
    have i2 : ∃ k : ℤ, intValue? (2 : ℝ) = some k ∧ 0 ≤ k :=
      ⟨2, (intValue?_eq_some_iff _ _).2 (by norm_num), by norm_num⟩
    exact ⟨⟨i2, Or.inl (i2.imp fun _ h => h.1)⟩, Or.inl (i2.imp fun _ h => h.1)⟩
  · refine Filter.Eventually.of_forall fun v => ?_
    have h2 : PowerExtension.real.powDefined 2 v := Or.inl two_pos
    have hz : Real.sinh 1 ≠ 0 := (Real.sinh_pos_iff.2 one_pos).ne'
    have h3 := PowerDerivativeLaws.real.int_defined _ (-3) hz
    push_cast at h3
    simp [rubi06_07_07Rule007ExpTimesSinhPowerReduction, DefinedWithPowers, evalWithPowers, env, Function.update, FieldInterpretation.real]
    exact ⟨h2, h3⟩

/-- 6.7.7 #7 fails over `ℂ` at `F = 2`, `b = c = 1`, `d = 1`, `n = -3`, `a = e = 0`: the result
  divides by
`e`. -/
theorem rubi06_07_07Rule007ExpTimesSinhPowerReduction_not_holds_complex : ¬rubi06_07_07Rule007ExpTimesSinhPowerReduction.HoldsForAllExponents .complex := by
  let env : String → ℂ := fun s => if s = "F" then 2 else if s = "b" ∨ s = "c" then 1 else
    if s = "d" then 1 else if s = "n" then -3 else 0
  refine rubi06_07_07Rule007ExpTimesSinhPowerReduction_not_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex env ?_ (by simp [env]) ?_
  · have hl : Complex.log 2 ≠ 0 := Toolkit.complex_log_two_ne_zero
    simp [rubi06_07_07Rule007ExpTimesSinhPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex,
      env, hl]
    norm_num
    have i2 : ∃ k : ℤ, intValue? (2 : ℂ) = some k ∧ 0 ≤ k :=
      ⟨2, (intValue?_eq_some_iff _ _).2 (by norm_num), by norm_num⟩
    exact ⟨⟨i2, Or.inl (i2.imp fun _ h => h.1)⟩, Or.inl (i2.imp fun _ h => h.1)⟩
  · refine Filter.Eventually.of_forall fun v => ?_
    have h2 : PowerExtension.complex.powDefined 2 v := Or.inl (Or.inl (by norm_num))
    have hz : Complex.sinh 1 ≠ 0 := Section06_07_07.complex_sinh_one_ne_zero
    have h3 := PowerDerivativeLaws.complex.int_defined _ (-3) hz
    push_cast at h3
    simp [rubi06_07_07Rule007ExpTimesSinhPowerReduction, DefinedWithPowers, evalWithPowers, env, Function.update, FieldInterpretation.complex]
    exact ⟨h2, h3⟩

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi06_07_07Rule015ExpTimesSechPowerClosedForm_holds_complex : rubi06_07_07Rule015ExpTimesSechPowerClosedForm.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi06_07_07Rule015ExpTimesSechPowerClosedFormNondegenerate) rfl []
    (by simp [rubi06_07_07Rule015ExpTimesSechPowerClosedForm, rubi06_07_07Rule015ExpTimesSechPowerClosedFormNondegenerate]) (by simp)
    rubi06_07_07Rule015ExpTimesSechPowerClosedFormNondegenerate_holds_complex

theorem OSR.Rubi.rubi06_07_07Rule015ExpTimesSechPowerClosedForm_holds_real : rubi06_07_07Rule015ExpTimesSechPowerClosedForm.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi06_07_07Rule015ExpTimesSechPowerClosedFormNondegenerate) rfl []
    (by simp [rubi06_07_07Rule015ExpTimesSechPowerClosedForm, rubi06_07_07Rule015ExpTimesSechPowerClosedFormNondegenerate]) (by simp)
    rubi06_07_07Rule015ExpTimesSechPowerClosedFormNondegenerate_holds_real

theorem OSR.Rubi.rubi06_07_07Rule016ExpTimesCschPowerClosedForm_holds_complex : rubi06_07_07Rule016ExpTimesCschPowerClosedForm.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi06_07_07Rule016ExpTimesCschPowerClosedFormNondegenerate) rfl []
    (by simp [rubi06_07_07Rule016ExpTimesCschPowerClosedForm, rubi06_07_07Rule016ExpTimesCschPowerClosedFormNondegenerate]) (by simp)
    rubi06_07_07Rule016ExpTimesCschPowerClosedFormNondegenerate_holds_complex

theorem OSR.Rubi.rubi06_07_07Rule016ExpTimesCschPowerClosedForm_holds_real : rubi06_07_07Rule016ExpTimesCschPowerClosedForm.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi06_07_07Rule016ExpTimesCschPowerClosedFormNondegenerate) rfl []
    (by simp [rubi06_07_07Rule016ExpTimesCschPowerClosedForm, rubi06_07_07Rule016ExpTimesCschPowerClosedFormNondegenerate]) (by simp)
    rubi06_07_07Rule016ExpTimesCschPowerClosedFormNondegenerate_holds_real

theorem OSR.Rubi.rubi06_07_07Rule017ExpTimesSechPowerReduction_holds_complex : rubi06_07_07Rule017ExpTimesSechPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi06_07_07Rule017ExpTimesSechPowerReductionNondegenerate) rfl []
    (by simp [rubi06_07_07Rule017ExpTimesSechPowerReduction, rubi06_07_07Rule017ExpTimesSechPowerReductionNondegenerate]) (by simp)
    rubi06_07_07Rule017ExpTimesSechPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi06_07_07Rule017ExpTimesSechPowerReduction_holds_real : rubi06_07_07Rule017ExpTimesSechPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi06_07_07Rule017ExpTimesSechPowerReductionNondegenerate) rfl []
    (by simp [rubi06_07_07Rule017ExpTimesSechPowerReduction, rubi06_07_07Rule017ExpTimesSechPowerReductionNondegenerate]) (by simp)
    rubi06_07_07Rule017ExpTimesSechPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi06_07_07Rule018ExpTimesCschPowerReduction_holds_complex : rubi06_07_07Rule018ExpTimesCschPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi06_07_07Rule018ExpTimesCschPowerReductionNondegenerate) rfl []
    (by simp [rubi06_07_07Rule018ExpTimesCschPowerReduction, rubi06_07_07Rule018ExpTimesCschPowerReductionNondegenerate]) (by simp)
    rubi06_07_07Rule018ExpTimesCschPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi06_07_07Rule018ExpTimesCschPowerReduction_holds_real : rubi06_07_07Rule018ExpTimesCschPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi06_07_07Rule018ExpTimesCschPowerReductionNondegenerate) rfl []
    (by simp [rubi06_07_07Rule018ExpTimesCschPowerReduction, rubi06_07_07Rule018ExpTimesCschPowerReductionNondegenerate]) (by simp)
    rubi06_07_07Rule018ExpTimesCschPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi06_07_07Rule005ExpTimesSinhPowerClosedForm_holds_complex : rubi06_07_07Rule005ExpTimesSinhPowerClosedForm.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi06_07_07Rule005ExpTimesSinhPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.int 0))]
    (by simp [rubi06_07_07Rule005ExpTimesSinhPowerClosedForm, rubi06_07_07Rule005ExpTimesSinhPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.pow (.app2 .add (.var "n") (.int 2)) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "c") (.int 2))) (.pow (.app1 .ln (.var "F")) (.int 2)))) (.int 0)) (by simp [rubi06_07_07Rule005ExpTimesSinhPowerClosedForm])
      have h1 := h (.ne (.var "n") (.int (-1))) (by simp [rubi06_07_07Rule005ExpTimesSinhPowerClosedForm])
      have h2 := h (.ne (.var "n") (.int (-2))) (by simp [rubi06_07_07Rule005ExpTimesSinhPowerClosedForm])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi06_07_07Rule005ExpTimesSinhPowerClosedForm])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_07_07Rule005ExpTimesSinhPowerClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_07_07Rule005ExpTimesSinhPowerClosedFormNondegenerate_holds_complex

theorem OSR.Rubi.rubi06_07_07Rule005ExpTimesSinhPowerClosedForm_holds_real : rubi06_07_07Rule005ExpTimesSinhPowerClosedForm.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi06_07_07Rule005ExpTimesSinhPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.int 0))]
    (by simp [rubi06_07_07Rule005ExpTimesSinhPowerClosedForm, rubi06_07_07Rule005ExpTimesSinhPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.pow (.app2 .add (.var "n") (.int 2)) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "c") (.int 2))) (.pow (.app1 .ln (.var "F")) (.int 2)))) (.int 0)) (by simp [rubi06_07_07Rule005ExpTimesSinhPowerClosedForm])
      have h1 := h (.ne (.var "n") (.int (-1))) (by simp [rubi06_07_07Rule005ExpTimesSinhPowerClosedForm])
      have h2 := h (.ne (.var "n") (.int (-2))) (by simp [rubi06_07_07Rule005ExpTimesSinhPowerClosedForm])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi06_07_07Rule005ExpTimesSinhPowerClosedForm])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_07_07Rule005ExpTimesSinhPowerClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_07_07Rule005ExpTimesSinhPowerClosedFormNondegenerate_holds_real

theorem OSR.Rubi.rubi06_07_07Rule006ExpTimesCoshPowerClosedForm_holds_complex : rubi06_07_07Rule006ExpTimesCoshPowerClosedForm.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi06_07_07Rule006ExpTimesCoshPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.int 0))]
    (by simp [rubi06_07_07Rule006ExpTimesCoshPowerClosedForm, rubi06_07_07Rule006ExpTimesCoshPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.pow (.app2 .add (.var "n") (.int 2)) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "c") (.int 2))) (.pow (.app1 .ln (.var "F")) (.int 2)))) (.int 0)) (by simp [rubi06_07_07Rule006ExpTimesCoshPowerClosedForm])
      have h1 := h (.ne (.var "n") (.int (-1))) (by simp [rubi06_07_07Rule006ExpTimesCoshPowerClosedForm])
      have h2 := h (.ne (.var "n") (.int (-2))) (by simp [rubi06_07_07Rule006ExpTimesCoshPowerClosedForm])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi06_07_07Rule006ExpTimesCoshPowerClosedForm])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_07_07Rule006ExpTimesCoshPowerClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_07_07Rule006ExpTimesCoshPowerClosedFormNondegenerate_holds_complex

theorem OSR.Rubi.rubi06_07_07Rule006ExpTimesCoshPowerClosedForm_holds_real : rubi06_07_07Rule006ExpTimesCoshPowerClosedForm.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi06_07_07Rule006ExpTimesCoshPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.int 0))]
    (by simp [rubi06_07_07Rule006ExpTimesCoshPowerClosedForm, rubi06_07_07Rule006ExpTimesCoshPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.pow (.app2 .add (.var "n") (.int 2)) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "c") (.int 2))) (.pow (.app1 .ln (.var "F")) (.int 2)))) (.int 0)) (by simp [rubi06_07_07Rule006ExpTimesCoshPowerClosedForm])
      have h1 := h (.ne (.var "n") (.int (-1))) (by simp [rubi06_07_07Rule006ExpTimesCoshPowerClosedForm])
      have h2 := h (.ne (.var "n") (.int (-2))) (by simp [rubi06_07_07Rule006ExpTimesCoshPowerClosedForm])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi06_07_07Rule006ExpTimesCoshPowerClosedForm])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_07_07Rule006ExpTimesCoshPowerClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_07_07Rule006ExpTimesCoshPowerClosedFormNondegenerate_holds_real

theorem OSR.Rubi.rubi06_07_07Rule008ExpTimesCoshPowerReduction_holds_complex : rubi06_07_07Rule008ExpTimesCoshPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi06_07_07Rule008ExpTimesCoshPowerReductionNondegenerate) rfl []
    (by simp [rubi06_07_07Rule008ExpTimesCoshPowerReduction, rubi06_07_07Rule008ExpTimesCoshPowerReductionNondegenerate]) (by simp)
    rubi06_07_07Rule008ExpTimesCoshPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi06_07_07Rule008ExpTimesCoshPowerReduction_holds_real : rubi06_07_07Rule008ExpTimesCoshPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi06_07_07Rule008ExpTimesCoshPowerReductionNondegenerate) rfl []
    (by simp [rubi06_07_07Rule008ExpTimesCoshPowerReduction, rubi06_07_07Rule008ExpTimesCoshPowerReductionNondegenerate]) (by simp)
    rubi06_07_07Rule008ExpTimesCoshPowerReductionNondegenerate_holds_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi06_07_07Rule011ExpTimesTanhPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule011ExpTimesTanhPowerRewriting.conditions rubi06_07_07Rule011ExpTimesTanhPowerRewriting.body rubi06_07_07Rule011ExpTimesTanhPowerRewriting.result rubi06_07_07Rule011ExpTimesTanhPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_07Rule011ExpTimesTanhPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero] at hc hF ⊢
  generalize env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e,
      env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, H1, H2, H3, H4, H5⟩ := hc
  simp only [L.fn.tanh_eq, L.fn.cosh_exp, L.fn.sinh_exp] at hF ⊢
  obtain ⟨H6, H7, H8⟩ := hF
  have hc_1 := L.fn.tanh_ne _ H7
  rw [L.fn.cosh_exp] at hc_1
  have hx1 : I.exp (d + e * x) ≠ 0 := (L.fn.exp_ne _)
  have hn1 : I.exp (d + e * x) ^ 2 + 1 ≠ 0 := fun h => hc_1 (by
    rw [show (I.exp (d + e * x) + (I.exp (d + e * x))⁻¹) * 2⁻¹ = (I.exp (d + e * x) ^ 2 + 1)
        * (1 / (2 * I.exp (d + e * x))) by (generalize I.exp (d + e * x) = X1 at *; field_simp), h,
        zero_mul])
  have hn2 : I.exp (d + e * x) - 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by
    rw [show (I.exp (d + e * x) - (I.exp (d + e * x))⁻¹) * 2⁻¹ * ((I.exp (d + e
        * x) + (I.exp (d + e * x))⁻¹) * 2⁻¹)⁻¹ = (I.exp (d + e * x) - 1) * ((I.exp (d + e
        * x) + 1) / (I.exp (d + e
        * x) ^ 2 + 1)) by (generalize I.exp (d + e * x) = X1 at *; field_simp; ring), h, zero_mul])
  have hn3 : I.exp (d + e * x) + 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by
    rw [show (I.exp (d + e * x) - (I.exp (d + e * x))⁻¹) * 2⁻¹ * ((I.exp (d + e
        * x) + (I.exp (d + e * x))⁻¹) * 2⁻¹)⁻¹ = (I.exp (d + e * x) + 1) * ((I.exp (d + e
        * x) - 1) / (I.exp (d + e
        * x) ^ 2 + 1)) by (generalize I.exp (d + e * x) = X1 at *; field_simp; ring), h, zero_mul])
  have hz1 : (I.exp (d + e * x) ^ 2 + 1) ^ (-k1) = ((I.exp (d + e
      * x) ^ 2 + 1) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) 0 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := (I.exp (d + e * x) - (I.exp (d + e * x))⁻¹) * 2⁻¹ * ((I.exp (d + e
      * x) + (I.exp (d + e * x))⁻¹) * 2⁻¹)⁻¹) (e := (k1 : 𝕜)) (r := (I.exp (d + e * x) - 1) ^ k1
      * (I.exp (d + e * x) + 1) ^ k1 * ((I.exp (d + e
      * x) ^ 2 + 1) ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (by
      rw [show (I.exp (d + e * x) - (I.exp (d + e * x))⁻¹) * 2⁻¹ * ((I.exp (d + e
          * x) + (I.exp (d + e * x))⁻¹) * 2⁻¹)⁻¹ = (I.exp (d + e * x) - 1) * (I.exp (d + e
          * x) + 1) * (I.exp (d + e
          * x) ^ 2 + 1) ^ (-1 : ℤ) by (generalize I.exp (d + e * x) = X1 at *; field_simp; ring),
          mul_zpow, mul_zpow, ← zpow_mul (I.exp (d + e * x) ^ 2 + 1),
          show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have he1 : I.exp (2 * (d + e * x)) = I.exp (d + e * x) ^ 2 := by
    rw [show 2 * (d + e * x) = d + e * x + (d + e * x) by ring, L.fn.exp_add]; ring
  simp only [he1]
  have hn4 : -1 + I.exp (d + e * x) ^ 2 ≠ 0 := by
    rw [show -1 + I.exp (d + e * x) ^ 2 = (I.exp (d + e * x) - 1) * (I.exp (d + e * x) + 1) by ring]
    exact mul_ne_zero (hn2) (hn3)
  have hp2 := L.pow_eq_of_zpow_eq (v := -1 + I.exp (d + e * x) ^ 2) (e := (k1 : 𝕜)) (r := (I.exp (d + e
      * x) - 1) ^ k1 * (I.exp (d + e * x) + 1) ^ k1) k1 (hn4)
      (by ring) (by
      rw [show -1 + I.exp (d + e * x) ^ 2 = (I.exp (d + e * x) - 1) * (I.exp (d + e
          * x) + 1) by ring, mul_zpow])
  have hn5 : 1 + I.exp (d + e * x) ^ 2 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hp3 := L.pow_eq_of_zpow_eq (v := 1 + I.exp (d + e * x) ^ 2) (e := (k1 : 𝕜)) (r := (I.exp (d + e
      * x) ^ 2 + 1) ^ k1) k1 (hn5)
      (by ring) (by
      rw [show 1 + I.exp (d + e * x) ^ 2 = (I.exp (d + e * x) ^ 2 + 1) by ring, ])
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨⟨H6, hp2.1⟩, hp3.1, (zpow_ne_zero k1 hn1)⟩, ?_⟩
  ring

theorem rubi06_07_07Rule011ExpTimesTanhPowerRewriting_holds_real : rubi06_07_07Rule011ExpTimesTanhPowerRewriting.HoldsForAllExponents .real := rubi06_07_07Rule011ExpTimesTanhPowerRewriting_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi06_07_07Rule011ExpTimesTanhPowerRewriting_holds_complex : rubi06_07_07Rule011ExpTimesTanhPowerRewriting.HoldsForAllExponents .complex := rubi06_07_07Rule011ExpTimesTanhPowerRewriting_holds_of_laws InterpretationLawsNearPoint.complex

theorem rubi06_07_07Rule012ExpTimesCothPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InverseFunctionLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule012ExpTimesCothPowerRewriting.conditions rubi06_07_07Rule012ExpTimesCothPowerRewriting.body rubi06_07_07Rule012ExpTimesCothPowerRewriting.result rubi06_07_07Rule012ExpTimesCothPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_07Rule012ExpTimesCothPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero] at hc hF ⊢
  generalize env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e,
      env "n" = n at *
  obtain ⟨⟨k, rfl⟩, -⟩ := hc
  obtain ⟨h1, h2, h3⟩ := hF
  have hs := L.fn.coth_ne _ h2
  have h4 := L.pow.ne_zero _ _ h3
  rw [L.fn.coth_eq] at h4
  have hch := left_ne_zero_of_mul h4
  have h5 : I.exp (2 * (d + e * x)) = I.exp (d + e * x) * I.exp (d + e * x) := by
    rw [← L.fn.exp_add]; exact congrArg I.exp (by ring)
  have h6 := L.fn.exp_ne (d + e * x)
  have e1 : 1 + I.exp (2 * (d + e * x)) = 2 * I.exp (d + e * x) * I.fn .cosh (d + e * x) := by
    rw [h5, L.fn.cosh_exp]; field_simp; ring
  have e2 : -1 + I.exp (2 * (d + e * x)) = 2 * I.exp (d + e * x) * I.fn .sinh (d + e * x) := by
    rw [h5, L.fn.sinh_exp]; field_simp; ring
  have h7 := mul_ne_zero (mul_ne_zero two_ne_zero h6) hch
  have h8 := mul_ne_zero (mul_ne_zero two_ne_zero h6) hs
  rw [e1, e2, L.fn.coth_eq]
  have p1 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h7 rfl rfl
  have p2 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h8 rfl rfl
  have p3 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h4 rfl rfl
  rw [p1.2, p2.2, p3.2]
  refine ⟨⟨⟨h1, p1.1⟩, p2.1, zpow_ne_zero k h8⟩, ?_⟩
  rw [mul_zpow, mul_zpow _ (I.fn .sinh _), mul_zpow _ (I.fn .sinh _)⁻¹, inv_zpow]
  have h9 := zpow_ne_zero k (mul_ne_zero two_ne_zero h6)
  have h10 := zpow_ne_zero k hs
  generalize (2 * I.exp (d + e * x)) ^ k = W at *
  generalize I.fn .sinh (d + e * x) ^ k = S at *
  generalize I.fn .cosh (d + e * x) ^ k = C at *
  field_simp

theorem rubi06_07_07Rule012ExpTimesCothPowerRewriting_holds_real : rubi06_07_07Rule012ExpTimesCothPowerRewriting.HoldsForAllExponents .real := rubi06_07_07Rule012ExpTimesCothPowerRewriting_holds_of_laws InverseFunctionLawsNearPoint.real

theorem rubi06_07_07Rule012ExpTimesCothPowerRewriting_holds_complex : rubi06_07_07Rule012ExpTimesCothPowerRewriting.HoldsForAllExponents .complex := rubi06_07_07Rule012ExpTimesCothPowerRewriting_holds_of_laws InverseFunctionLawsNearPoint.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi06_07_07Rule013ExpTimesSechPowerReduction` where the denominator of the result is not zero. -/
def rubi06_07_07Rule013ExpTimesSechPowerReductionNondegenerate : CalculusRule := {rubi06_07_07Rule013ExpTimesSechPowerReduction with
  id := rubi06_07_07Rule013ExpTimesSechPowerReduction.id ++ "Nondegenerate"
  conditions := rubi06_07_07Rule013ExpTimesSechPowerReduction.conditions ++ [.ne (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.pow
      (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b")
      (.int 2))) (.pow (.var "c") (.int 2))) (.pow (.app1 .ln (.var "F")) (.int 2)))) (.int 0)]}

theorem rubi06_07_07Rule013ExpTimesSechPowerReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (K : ExponentialBaseLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule013ExpTimesSechPowerReductionNondegenerate.conditions rubi06_07_07Rule013ExpTimesSechPowerReductionNondegenerate.body
        rubi06_07_07Rule013ExpTimesSechPowerReductionNondegenerate.result rubi06_07_07Rule013ExpTimesSechPowerReductionNondegenerate.integrals := by
  refine L.reduction_holds_with_exponentials (derivative% rubi06_07_07Rule013ExpTimesSechPowerReductionNondegenerate) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi06_07_07Rule013ExpTimesSechPowerReductionNondegenerate, rubi06_07_07Rule013ExpTimesSechPowerReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm, IsDifferentiableExponentialTerm] at hc hF hN ⊢
  generalize env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e,
      env "n" = n at *
  obtain ⟨⟨H1, H2⟩, Ho1, H3, H4, H5, H6, ⟨H7, hd⟩⟩ := hc
  obtain ⟨H11, H12, H13⟩ := hF
  have H8 : I.ln F * b * c + -1 * e
      * n ≠ 0 := fun h => hd (by linear_combination (-(b * c * I.ln F + e * n)) * h)
  have H10 : b * c * I.ln F + e
      * n ≠ 0 := fun h => hd (by linear_combination (-(b * c * I.ln F - e * n)) * h)
  have hp1 := L.shift (v := I.fn .sech (d + e * x)) (e := n + 1) (r := P.pow (I.fn .sech (d + e
      * x)) n * I.fn .sech (d + e * x)) 1 1 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := I.fn .sech (d + e * x)) (e := n + -1) (r := P.pow (I.fn .sech (d + e
      * x)) n * (I.fn .sech (d + e * x))⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := I.fn .sech (d + e
      * x)) (e := n + 1 + -1) (r := P.pow (I.fn .sech (d + e * x)) n) 1 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := I.fn .sech (d + e * x)) (e := n + 2) (r := P.pow (I.fn .sech (d + e
      * x)) n * I.fn .sech (d + e * x) ^ 2) 1 2 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : b * c ≠ 0 := by
    rw [show b * c = b * c by ring]
    exact mul_ne_zero (H4) (H3)
  obtain ⟨hb1, hb1p⟩ := K.defined F (a * c) (b * c) 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.1) (Or.inl hn1)
  have hn2 : b * c * I.ln F - e * n ≠ 0 := fun h => H8 (by linear_combination h)
  have hn3 : e ^ 2 * n ^ 2 + -1 * b ^ 2 * c ^ 2 * I.ln F ^ 2 ≠ 0 := by
    rw [show e ^ 2 * n ^ 2 + -1 * b ^ 2 * c ^ 2 * I.ln F ^ 2 = (-1) * (b * c * I.ln F - e * n)
        * (b * c * I.ln F + e * n) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (H10)
  refine ⟨⟨H11, H12, hp4.1⟩, ⟨⟨⟨⟨⟨⟨hb1, H11⟩, H12, H13⟩, hb1, hn3⟩, ⟨⟨H11, H12, hp1.1⟩,
      L.sinh_defined _⟩, hb1, hn3⟩, hb1, hn3⟩, ⟨⟨⟨⟨fun h => absurd h (by decide),
      fun _ => FunctionHasDerivativeAt.sech L.fn H12 rfl⟩, fun h => absurd h (by decide)⟩,
      fun _ => FunctionHasDerivativeAt.sech L.fn H12 rfl, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, ⟨⟨⟨fun _ => ⟨rfl, hb1, hb1p⟩, fun h => absurd h (by decide)⟩,
      ⟨⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
      ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, ⟨fun _ => ⟨rfl, hb1, hb1p⟩,
      fun h => absurd h (by decide)⟩, ⟨⟨fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, ⟨fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide),
      ⟨⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
      ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow F (c * (a + b * x)) * P.pow (I.fn .sech (d + e * x)) n * e * n
      * (b * c * I.ln F + e * n * I.fn .sech (d + e * x) * I.fn .sinh (d + e * x) + e
      * I.fn .sech (d + e * x) * I.fn .sinh (d + e * x)))) / ((b * c * I.ln F - e * n) * (b * c
      * I.ln F + e * n))) (tanh_eq_sinh_mul_sech L.fn (d + e * x)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow F (c * (a + b * x)) * P.pow (I.fn .sech (d + e * x)) n * e ^ 2
      * n * I.fn .sech (d + e * x)) / ((b * c * I.ln F - e * n) * (b * c * I.ln F + e
      * n))) (cosh_eq_inv_sech L.fn (d + e * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow F (c * (a + b * x)) * P.pow (I.fn .sech (d + e * x)) n * e ^ 2
      * n * I.fn .sech (d + e * x) ^ 2 * (n + 1))) / ((b * c * I.ln F - e * n) * (b * c
      * I.ln F + e * n))) (sinh_sq_eq_inv_sech_sq_sub_one L.fn (d + e * x)) ?_
  have hx1 : I.fn .sech (d + e * x) ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hn4 : b * c * I.ln F - e * n ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize I.ln F = X1 at *
  generalize I.fn .sech (d + e * x) = X2 at *
  generalize P.pow X2 n = X3 at *
  generalize P.pow F (c * (a + b * x)) = X4 at *
  generalize I.fn .tanh (d + e * x) = X5 at *
  generalize I.fn .sinh (d + e * x) = X6 at *
  generalize I.fn .cosh (d + e * x) = X7 at *
  generalize eD1 : e ^ 2 * n ^ 2 + -1 * b ^ 2 * c ^ 2 * X1 ^ 2 = D1 at *
  generalize eD2 : b * c * X1 - e * n = D2 at *
  generalize eD3 : b * c * X1 + e * n = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi06_07_07Rule013ExpTimesSechPowerReductionNondegenerate_holds_real : rubi06_07_07Rule013ExpTimesSechPowerReductionNondegenerate.HoldsForAllExponents .real :=
    rubi06_07_07Rule013ExpTimesSechPowerReductionNondegenerate_holds_of_laws InterpretationLaws.real (.real .none)

theorem rubi06_07_07Rule013ExpTimesSechPowerReductionNondegenerate_holds_complex : rubi06_07_07Rule013ExpTimesSechPowerReductionNondegenerate.HoldsForAllExponents .complex :=
    rubi06_07_07Rule013ExpTimesSechPowerReductionNondegenerate_holds_of_laws InterpretationLaws.complex (.complex .none)

/-- `rubi06_07_07Rule014ExpTimesCschPowerReduction` where the denominator of the result is not zero. -/
def rubi06_07_07Rule014ExpTimesCschPowerReductionNondegenerate : CalculusRule := {rubi06_07_07Rule014ExpTimesCschPowerReduction with
  id := rubi06_07_07Rule014ExpTimesCschPowerReduction.id ++ "Nondegenerate"
  conditions := rubi06_07_07Rule014ExpTimesCschPowerReduction.conditions ++ [.ne (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.pow
      (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b")
      (.int 2))) (.pow (.var "c") (.int 2))) (.pow (.app1 .ln (.var "F")) (.int 2)))) (.int 0)]}

theorem rubi06_07_07Rule014ExpTimesCschPowerReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (K : ExponentialBaseLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule014ExpTimesCschPowerReductionNondegenerate.conditions rubi06_07_07Rule014ExpTimesCschPowerReductionNondegenerate.body
        rubi06_07_07Rule014ExpTimesCschPowerReductionNondegenerate.result rubi06_07_07Rule014ExpTimesCschPowerReductionNondegenerate.integrals := by
  refine L.reduction_holds_with_exponentials (derivative% rubi06_07_07Rule014ExpTimesCschPowerReductionNondegenerate) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi06_07_07Rule014ExpTimesCschPowerReductionNondegenerate, rubi06_07_07Rule014ExpTimesCschPowerReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm, IsDifferentiableExponentialTerm] at hc hF hN ⊢
  generalize env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e,
      env "n" = n at *
  obtain ⟨⟨H1, H2⟩, Ho1, H3, H4, H5, H6, ⟨H7, hd⟩⟩ := hc
  obtain ⟨H11, H12, H13⟩ := hF
  have H8 : I.ln F * b * c + -1 * e
      * n ≠ 0 := fun h => hd (by linear_combination (-(b * c * I.ln F + e * n)) * h)
  have H10 : b * c * I.ln F + e
      * n ≠ 0 := fun h => hd (by linear_combination (-(b * c * I.ln F - e * n)) * h)
  have hp1 := L.shift (v := I.fn .csch (d + e * x)) (e := n + 1) (r := P.pow (I.fn .csch (d + e
      * x)) n * I.fn .csch (d + e * x)) 1 1 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := I.fn .csch (d + e * x)) (e := n + -1) (r := P.pow (I.fn .csch (d + e
      * x)) n * (I.fn .csch (d + e * x))⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := I.fn .csch (d + e
      * x)) (e := n + 1 + -1) (r := P.pow (I.fn .csch (d + e * x)) n) 1 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := I.fn .csch (d + e * x)) (e := n + 2) (r := P.pow (I.fn .csch (d + e
      * x)) n * I.fn .csch (d + e * x) ^ 2) 1 2 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : b * c ≠ 0 := by
    rw [show b * c = b * c by ring]
    exact mul_ne_zero (H4) (H3)
  obtain ⟨hb1, hb1p⟩ := K.defined F (a * c) (b * c) 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.1) (Or.inl hn1)
  have hn2 : b * c * I.ln F - e * n ≠ 0 := fun h => H8 (by linear_combination h)
  have hn3 : e ^ 2 * n ^ 2 + -1 * b ^ 2 * c ^ 2 * I.ln F ^ 2 ≠ 0 := by
    rw [show e ^ 2 * n ^ 2 + -1 * b ^ 2 * c ^ 2 * I.ln F ^ 2 = (-1) * (b * c * I.ln F - e * n)
        * (b * c * I.ln F + e * n) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (H10)
  refine ⟨⟨H11, H12, hp4.1⟩, ⟨⟨⟨⟨⟨⟨hb1, H11⟩, H12, H13⟩, hb1, hn3⟩, ⟨⟨H11, H12, hp1.1⟩,
      L.cosh_defined _⟩, hb1, hn3⟩, hb1, hn3⟩, ⟨⟨⟨⟨fun h => absurd h (by decide),
      fun _ => FunctionHasDerivativeAt.csch L.fn H12 rfl⟩, fun h => absurd h (by decide)⟩,
      fun _ => FunctionHasDerivativeAt.csch L.fn H12 rfl, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, ⟨⟨⟨fun _ => ⟨rfl, hb1, hb1p⟩, fun h => absurd h (by decide)⟩,
      ⟨⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
      ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, ⟨fun _ => ⟨rfl, hb1, hb1p⟩,
      fun h => absurd h (by decide)⟩, ⟨⟨fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, ⟨fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide),
      ⟨⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
      ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow F (c * (a + b * x)) * P.pow (I.fn .csch (d + e * x)) n * e * n
      * (b * c * I.ln F + I.fn .cosh (d + e * x) * I.fn .csch (d + e * x) * e
      * n + I.fn .cosh (d + e * x) * I.fn .csch (d + e * x) * e))) / ((b * c * I.ln F - e * n)
      * (b * c * I.ln F + e * n))) (coth_eq_cosh_mul_csch L.fn (d + e * x)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow F (c * (a + b * x)) * P.pow (I.fn .csch (d + e * x)) n
      * I.fn .csch (d + e * x) * e ^ 2 * n) / ((b * c * I.ln F - e * n) * (b * c * I.ln F + e
      * n))) (sinh_eq_inv_csch L.fn (d + e * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow F (c * (a + b * x)) * P.pow (I.fn .csch (d + e * x)) n
      * I.fn .csch (d + e * x) ^ 2 * e ^ 2 * n * (n + 1))) / ((b * c * I.ln F - e * n) * (b * c
      * I.ln F + e * n))) (cosh_sq_eq_one_add_inv_csch_sq L.fn (d + e * x)) ?_
  have hx1 : I.fn .csch (d + e * x) ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hn4 : b * c * I.ln F - e * n ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize I.ln F = X1 at *
  generalize I.fn .csch (d + e * x) = X2 at *
  generalize P.pow X2 n = X3 at *
  generalize P.pow F (c * (a + b * x)) = X4 at *
  generalize I.fn .coth (d + e * x) = X5 at *
  generalize I.fn .cosh (d + e * x) = X6 at *
  generalize I.fn .sinh (d + e * x) = X7 at *
  generalize eD1 : e ^ 2 * n ^ 2 + -1 * b ^ 2 * c ^ 2 * X1 ^ 2 = D1 at *
  generalize eD2 : b * c * X1 - e * n = D2 at *
  generalize eD3 : b * c * X1 + e * n = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi06_07_07Rule014ExpTimesCschPowerReductionNondegenerate_holds_real : rubi06_07_07Rule014ExpTimesCschPowerReductionNondegenerate.HoldsForAllExponents .real :=
    rubi06_07_07Rule014ExpTimesCschPowerReductionNondegenerate_holds_of_laws InterpretationLaws.real (.real .none)

theorem rubi06_07_07Rule014ExpTimesCschPowerReductionNondegenerate_holds_complex : rubi06_07_07Rule014ExpTimesCschPowerReductionNondegenerate.HoldsForAllExponents .complex :=
    rubi06_07_07Rule014ExpTimesCschPowerReductionNondegenerate_holds_of_laws InterpretationLaws.complex (.complex .none)

end

end OSR.Rubi
