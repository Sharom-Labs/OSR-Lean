module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Toolkit.LogarithmProducts
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LogarithmCutValues
import OSR.Toolkit.MonomialDerivatives

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open OSR.Toolkit

def rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.sampleAssignment (s : String) : ℂ := if s="b" ∨ s="c" ∨ s="d" ∨ s="n" ∨ s="f" then 1 else if s="r" then -1 else 0

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopy with NeQ[Multiply[d, f, Add[m, 1]], 0]; NeQ[Multiply[d, Add[m, 1]], 0] (numerically checked) -/
def rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.app2 .add (.var "q") (.int 1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.app2 .add (.var "q") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "q", "r"]
  conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "r") (.app2 .add (.var "q") (.int 1)))) (.int 1)) (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0),
    .ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 9076
  description := "rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopy with NeQ[Multiply[d, f, Add[m, 1]], 0]; NeQ[Multiply[d, Add[m, 1]], 0] (numerically checked)"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:2" "3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p.m#2"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open OSR.Toolkit

/-- counterexample: At −1 the source is defined on a neighbourhood. The complex logarithm has limiting values πi and −πi on the two lips. The resulting primitive takes different limiting values there. Residual functions can be chosen affine with their prescribed slopes at this point. -/
theorem rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate_not_holds_complex_integer_exponents : ¬ rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.Holds .complex := by
  have cs : ∀ g ∈ rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.conditions, g.Holds FieldInterpretation.complex rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.sampleAssignment := by
    norm_num [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.sampleAssignment, Condition.Holds, Defined, eval, FieldInterpretation.complex]
  have dom : ∀ᶠ w in 𝓝 (-1:ℂ), Defined FieldInterpretation.complex (Function.update rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.sampleAssignment "x" w) rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with w hw
    norm_num [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.complex, hw]
  apply not_holds_complex_across_log_cut rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate rfl rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.sampleAssignment _ cs dom
  · intro k hc
    norm_num [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.sampleAssignment,assignmentWithIntegralValues, eval, FieldInterpretation.complex] at hc
    let P (p : ℂ × ℂ) := p.1 * p.2 + -((p.1 + 1) * k "I1")
    have eq := Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) hc
    dsimp only [P] at eq
    have nonzero := mul_ne_zero (show (Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
    generalize (Real.pi:ℂ)*Complex.I = u at eq nonzero
    apply nonzero
    linear_combination (-1/2:ℂ)*eq
  · intro i hi
    simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate] at hi
    subst i
    rfl

def rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.sampleAssignment (s : String) : ℂ := if s="b" ∨ s="c" ∨ s="d" ∨ s="n" ∨ s="f" then 1 else if s="r" then -1 else 0

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3 with NeQ[Multiply[d, f, Add[m, 1]], 0]; NeQ[Multiply[d, Add[m, 1]], 0] (numerically checked) -/
def rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate : CalculusRule where
  id := "integration.rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.app2 .add (.var "q") (.int 1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.app2 .add (.var "q") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "q", "r"]
  conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "r") (.app2 .add (.var "q") (.int 1)))) (.int 1)) (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0),
    .ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 9090
  description := "rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3 with NeQ[Multiply[d, f, Add[m, 1]], 0]; NeQ[Multiply[d, Add[m, 1]], 0] (numerically checked)"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:3" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#3"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open OSR.Toolkit

/-- counterexample: At −1 the source is defined on a neighbourhood. The complex logarithm has limiting values πi and −πi on the two lips. The resulting primitive takes different limiting values there. Residual functions can be chosen affine with their prescribed slopes at this point. -/
theorem rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate_not_holds_complex_integer_exponents : ¬ rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.Holds .complex := by
  have cs : ∀ g ∈ rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.conditions, g.Holds FieldInterpretation.complex rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.sampleAssignment := by
    norm_num [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate, rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.sampleAssignment, Condition.Holds, Defined, eval, FieldInterpretation.complex]
  have dom : ∀ᶠ w in 𝓝 (-1:ℂ), Defined FieldInterpretation.complex (Function.update rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.sampleAssignment "x" w) rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with w hw
    norm_num [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate, rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.complex, hw]
  apply not_holds_complex_across_log_cut rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate rfl rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.sampleAssignment _ cs dom
  · intro k hc
    norm_num [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate, rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.sampleAssignment,assignmentWithIntegralValues, eval, FieldInterpretation.complex] at hc
    let P (p : ℂ × ℂ) := p.1 * p.2 + -((p.1 + 1) * k "I1")
    have eq := Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) hc
    dsimp only [P] at eq
    have nonzero := mul_ne_zero (show (Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
    generalize (Real.pi:ℂ)*Complex.I = u at eq nonzero
    apply nonzero
    linear_combination (-1/2:ℂ)*eq
  · intro i hi
    simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate] at hi
    subst i
    rfl

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
set_option linter.unusedSimpArgs false

theorem Section03_01_04.complex_zpow_add_one (A : ℂ) (k : ℤ) (h : A ≠ 0 ∨ 0 ≤ k) : A^(k+1) = A^k * A := by
  rcases h with h | h
  · exact zpow_add_one₀ h k
  · lift k to ℕ using h
    rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast, pow_succ]

theorem Section03_01_04.mul_div_cancel_of_monomial_ne_zero (c t : ℂ) (j : ℤ) (h : c*t^j ≠ 0) : t*((j:ℂ)/t)=j := by
  by_cases ht : t = 0
  · subst t
    by_cases hj : j = 0
    · simp [hj]
    · simp [zero_zpow j hj] at h
  · field_simp

def rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerateConstantLogCase : CalculusRule := { rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate with
  id := rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.id ++ "ConstantLogCase"
  conditions := rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.conditions ++ [Toolkit.constantLogTerm] }

theorem rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerateConstantLogCase_holds_complex_integer_exponents : rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerateConstantLogCase.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerateConstantLogCase.conditions rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.body
    rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.result rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.integrals
  intro env guards t hF
  have hc : ∀ g ∈ rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.conditions, g.Holds FieldInterpretation.complex env := fun g hg => guards g (by simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerateConstantLogCase, hg])
  have guard := guards Toolkit.constantLogTerm (by simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerateConstantLogCase])
  simp [Toolkit.constantLogTerm,Condition.Holds,Defined,eval,FieldInterpretation.complex] at guard
  have hm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hW1 : env "d" * env "f" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW2 : env "d" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel0 : env "m" + env "r" * (env "q" + 1) + 1 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "r") (.app2 .add (.var "q") (.int 1)))) (.int 1)) (.int 0)) (by simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  rcases hkq : intValue? (env "q") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkq] at h
  rcases hkr : intValue? (env "r") with _ | r
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkq, hkr] at h
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkq, hkr, hkn] at h
  have hm : env "m" = (k : ℂ) := (intValue?_eq_some_iff _ _).1 hkm
  have hq : env "q" = (l : ℂ) := (intValue?_eq_some_iff _ _).1 hkq
  have hr : env "r" = (r : ℂ) := (intValue?_eq_some_iff _ _).1 hkr
  have hn : env "n" = (j : ℂ) := (intValue?_eq_some_iff _ _).1 hkn
  have hrel : (k : ℂ) + (r : ℂ) * ((l : ℂ) + 1) + 1 = 0 := by rw [← hm, ← hr, ← hq]; exact hrel0
  have e1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  have e2 : intValue? (env "q" + 1) = some (l + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hq]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.body →
      ((k < 0 → ¬env "f" = 0 ∧ ¬w = 0) ∧ (r < 0 → ¬w = 0) ∧ (l < 0 → ¬env "d" + env "e" * w ^ r = 0)) ∧
        (j < 0 → ¬w = 0) ∧ env "c" * w ^ j ≠ 0 := by
    intro w h
    simpa [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkq, hkr, hkn] using h
  have hW1' := hW1
  have hW2' := hW2
  simp only [ne_eq, mul_eq_zero, not_or] at hW1' hW2'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, hkm, hkr, e2]
    exact ⟨h1, h2, fun h => h3 (by omega)⟩
  · filter_upwards [hF] with w hw
    obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hD w hw
    simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, assignmentWithIntegralValues, e1, e2, hkr, hkn, hm1]
    grind
  · simp only [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨⟨hk0, hr0, hl0⟩, -, hc0⟩ := hD t hF.self_of_nhds
    have hΦ' : HasDerivAt (Φ "I1") ((env "f" * t) ^ k * (env "d" + env "e" * t ^ r) ^ (l + 1)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkm, hkr, e2]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.body = (env "f" * t) ^ k * (env "d" + env "e" * t ^ r) ^ l * (env "a" + env "b" * Complex.log (env "c" * t ^ j)) := by
      simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, eval, FieldInterpretation.complex, hkm, hkq, hkr, hkn]
    set u1 := (env "d" * env "f" * (env "m" + 1))⁻¹ with hu1_def
    set u2 := (env "d" * (env "m" + 1))⁻¹ with hu2_def
    have hU1 : env "d" * env "f" * (env "m" + 1) * u1 = 1 := by rw [hu1_def]; exact mul_inv_cancel₀ hW1
    have hU2 : env "d" * (env "m" + 1) * u2 = 1 := by rw [hu2_def]; exact mul_inv_cancel₀ hW2
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.result) =
        fun w => (env "f" * w) ^ (k + 1) * (env "d" + env "e" * w ^ r) ^ (l + 1) * (env "a" + env "b" * Complex.log (env "c" * w ^ j)) * u1 + -1 * env "b" * env "n" * u2 * Φ "I1" w := by
      funext w
      simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, eval, FieldInterpretation.complex, assignmentWithIntegralValues, e1, e2, hkr, hkn, hm1, hu1_def, hu2_def]
    rw [hfun, hEF]
    have hz : (env "f" * t) ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k < 0
      · exact Or.inl (mul_ne_zero (hk0 h).1 (hk0 h).2)
      · exact Or.inr (by omega)
    have hz0 : (env "f" * t) ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (mul_ne_zero (hk0 h).1 (hk0 h).2)
      · exact Or.inr (by omega)
    have hx : t ≠ 0 ∨ 0 ≤ r := by
      by_cases h : r < 0
      · exact Or.inl (hr0 h)
      · exact Or.inr (by omega)
    have hDz : (env "d" + env "e" * t ^ r) ≠ 0 ∨ 0 ≤ l + 1 := by
      by_cases h : l < 0
      · exact Or.inl (hl0 h)
      · exact Or.inr (by omega)
    have hDz0 : (env "d" + env "e" * t ^ r) ≠ 0 ∨ 0 ≤ l := by
      by_cases h : l < 0
      · exact Or.inl (hl0 h)
      · exact Or.inr (by omega)
    have key : (r : ℂ) * t ^ (r - 1) * t = (r : ℂ) * t ^ r := by
      rcases em (r = 0) with h0 | h0
      · subst h0; simp
      · have h' : t ≠ 0 ∨ 0 ≤ r - 1 := by
          by_cases h : r < 0
          · exact Or.inl (hr0 h)
          · exact Or.inr (by omega)
        rw [show t ^ r = t ^ (r - 1) * t by rw [← Section03_01_04.complex_zpow_add_one _ _ h', sub_add_cancel]]
        ring
    have hd1 : HasDerivAt (fun w => (env "a" + env "b" * Complex.log (env "c" * w ^ j))) (env "b" * ((j : ℂ) / t)) t :=
      by
        rcases guard with hb | hz
        · simpa [hb] using hasDerivAt_const t (env "a")
        · have hj : j = 0 := by exact_mod_cast (hz.symm.trans hn).symm
          simpa [hj] using hasDerivAt_const t (env "a" + env "b"*Complex.log (env "c"))
    have hFd : HasDerivAt (fun w => (env "f" * w) ^ (k + 1)) (((k + 1 : ℤ) : ℂ) * (env "f" * t) ^ (k + 1 - 1) * (env "f" * 1)) t :=
      HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hz) ((hasDerivAt_id' t).const_mul (env "f"))
    have hin : HasDerivAt (fun w => (env "d" + env "e" * w ^ r)) (env "e" * ((r : ℂ) * t ^ (r - 1))) t :=
      ((hasDerivAt_zpow r t hx).const_mul (env "e")).const_add (env "d")
    have hDd := HasDerivAt.comp t (hasDerivAt_zpow (l + 1) _ hDz) hin
    refine ((((hFd.mul hDd).mul hd1).mul_const u1).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right, Pi.mul_apply]
    rw [Section03_01_04.complex_zpow_add_one _ _ hz0, Section03_01_04.complex_zpow_add_one _ _ hDz0]
    have htX := Section03_01_04.mul_div_cancel_of_monomial_ne_zero _ t j hc0
    generalize (env "f" * t) ^ k = P
    generalize (env "d" + env "e" * t ^ r) ^ l = V
    generalize t ^ (r - 1) = R at key ⊢
    generalize t ^ r = Tr at key ⊢
    generalize Complex.log (env "c" * t ^ j) = Lg at htX ⊢
    generalize (j : ℂ) / t = X at htX ⊢
    clear_value u1 u2
    simp only [hm, hq, hn] at hU1 hU2 ⊢
    push_cast
    linear_combination (P * V) * ((env "a" + env "b" * Lg + (env "d" + env "e" * Tr) * env "b" * (j : ℂ) * u2) * hU1 -
      ((env "d" + env "e" * Tr) * env "b" * (j : ℂ) * env "f" * u1) * hU2 +
      ((env "a" + env "b" * Lg) * env "f" * u1 * env "e" * Tr) * hrel +
      ((env "a" + env "b" * Lg) * env "f" * u1 * ((l : ℂ) + 1) * env "e") * key +
      ((env "d" + env "e" * Tr) * env "b" * env "f" * u1) * htX)

def rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3NondegenerateConstantLogCase : CalculusRule := { rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate with
  id := rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.id ++ "ConstantLogCase"
  conditions := rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.conditions ++ [Toolkit.constantLogTerm] }

theorem rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3NondegenerateConstantLogCase_holds_complex_integer_exponents : rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3NondegenerateConstantLogCase.Holds .complex := rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerateConstantLogCase_holds_complex_integer_exponents

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **3.1.4 #2** with `d f (m + 1) ≠ 0` and `m + r (q + 1) + 1 = 0`, over ℝ: integration by parts. -/
theorem rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate_holds_real_integer_exponents : rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.conditions rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.body
    rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.result rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hW1 : env "d" * env "f" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW2 : env "d" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel0 : env "m" + env "r" * (env "q" + 1) + 1 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "r") (.app2 .add (.var "q") (.int 1)))) (.int 1)) (.int 0)) (by simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkq : intValue? (env "q") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq] at h
  rcases hkr : intValue? (env "r") with _ | r
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkr] at h
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkr, hkn] at h
  have hm : env "m" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have hq : env "q" = (l : ℝ) := (intValue?_eq_some_iff _ _).1 hkq
  have hr : env "r" = (r : ℝ) := (intValue?_eq_some_iff _ _).1 hkr
  have hn : env "n" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have hrel : (k : ℝ) + (r : ℝ) * ((l : ℝ) + 1) + 1 = 0 := by rw [← hm, ← hr, ← hq]; exact hrel0
  have e1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  have e2 : intValue? (env "q" + 1) = some (l + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hq]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.body →
      ((k < 0 → ¬env "f" = 0 ∧ ¬w = 0) ∧ (r < 0 → ¬w = 0) ∧ (l < 0 → ¬env "d" + env "e" * w ^ r = 0)) ∧
        (j < 0 → ¬w = 0) ∧ 0 < env "c" * w ^ j := by
    intro w h
    simpa [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkr, hkn] using h
  have hW1' := hW1
  have hW2' := hW2
  simp only [ne_eq, mul_eq_zero, not_or] at hW1' hW2'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkm, hkr, e2]
    exact ⟨h1, h2, fun h => h3 (by omega)⟩
  · filter_upwards [hF] with w hw
    obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hD w hw
    simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, e1, e2, hkr, hkn, hm1]
    first
      | exact ⟨⟨⟨fun h => h1 (by omega), h2, fun h => h3 (by omega)⟩, h4, h5⟩, hW1', hW2'⟩
      | exact ⟨⟨⟨⟨fun h => h1 (by omega), h2, fun h => h3 (by omega)⟩, h4, h5⟩, hW1'⟩, hW2'⟩
  · simp only [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨⟨hk0, hr0, hl0⟩, -, hc0⟩ := hD t hF.self_of_nhds
    have hΦ' : HasDerivAt (Φ "I1") ((env "f" * t) ^ k * (env "d" + env "e" * t ^ r) ^ (l + 1)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkm, hkr, e2]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.body = (env "f" * t) ^ k * (env "d" + env "e" * t ^ r) ^ l * (env "a" + env "b" * Real.log (env "c" * t ^ j)) := by
      simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, hkq, hkr, hkn]
    set u1 := (env "d" * env "f" * (env "m" + 1))⁻¹ with hu1_def
    set u2 := (env "d" * (env "m" + 1))⁻¹ with hu2_def
    have hU1 : env "d" * env "f" * (env "m" + 1) * u1 = 1 := by rw [hu1_def]; exact mul_inv_cancel₀ hW1
    have hU2 : env "d" * (env "m" + 1) * u2 = 1 := by rw [hu2_def]; exact mul_inv_cancel₀ hW2
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.result) =
        fun w => (env "f" * w) ^ (k + 1) * (env "d" + env "e" * w ^ r) ^ (l + 1) * (env "a" + env "b" * Real.log (env "c" * w ^ j)) * u1 + -1 * env "b" * env "n" * u2 * Φ "I1" w := by
      funext w
      simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, e1, e2, hkr, hkn, hm1, hu1_def, hu2_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hz : (env "f" * t) ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k < 0
      · exact Or.inl (mul_ne_zero (hk0 h).1 (hk0 h).2)
      · exact Or.inr (by omega)
    have hz0 : (env "f" * t) ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (mul_ne_zero (hk0 h).1 (hk0 h).2)
      · exact Or.inr (by omega)
    have hx : t ≠ 0 ∨ 0 ≤ r := by
      by_cases h : r < 0
      · exact Or.inl (hr0 h)
      · exact Or.inr (by omega)
    have hDz : (env "d" + env "e" * t ^ r) ≠ 0 ∨ 0 ≤ l + 1 := by
      by_cases h : l < 0
      · exact Or.inl (hl0 h)
      · exact Or.inr (by omega)
    have hDz0 : (env "d" + env "e" * t ^ r) ≠ 0 ∨ 0 ≤ l := by
      by_cases h : l < 0
      · exact Or.inl (hl0 h)
      · exact Or.inr (by omega)
    have key : (r : ℝ) * t ^ (r - 1) * t = (r : ℝ) * t ^ r := by
      rcases em (r = 0) with h0 | h0
      · subst h0; simp
      · have h' : t ≠ 0 ∨ 0 ≤ r - 1 := by
          by_cases h : r < 0
          · exact Or.inl (hr0 h)
          · exact Or.inr (by omega)
        rw [show t ^ r = t ^ (r - 1) * t by rw [← Toolkit.zpow_add_one_of _ _ h', sub_add_cancel]]
        ring
    have hd1 : HasDerivAt (fun w => (env "a" + env "b" * Real.log (env "c" * w ^ j))) (env "b" * ((j : ℝ) / t)) t :=
      ((Toolkit.hasDerivAt_log_monomial _ t j hc0).const_mul _).const_add _
    have hFd : HasDerivAt (fun w => (env "f" * w) ^ (k + 1)) (((k + 1 : ℤ) : ℝ) * (env "f" * t) ^ (k + 1 - 1) * (env "f" * 1)) t :=
      HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hz) ((hasDerivAt_id' t).const_mul (env "f"))
    have hin : HasDerivAt (fun w => (env "d" + env "e" * w ^ r)) (env "e" * ((r : ℝ) * t ^ (r - 1))) t :=
      ((hasDerivAt_zpow r t hx).const_mul (env "e")).const_add (env "d")
    have hDd := HasDerivAt.comp t (hasDerivAt_zpow (l + 1) _ hDz) hin
    refine ((((hFd.mul hDd).mul hd1).mul_const u1).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right, Pi.mul_apply]
    rw [Toolkit.zpow_add_one_of _ _ hz0, Toolkit.zpow_add_one_of _ _ hDz0]
    have htX := mul_intCast_div_self_of_monomial_pos _ t j hc0
    generalize (env "f" * t) ^ k = P
    generalize (env "d" + env "e" * t ^ r) ^ l = V
    generalize t ^ (r - 1) = R at key ⊢
    generalize t ^ r = Tr at key ⊢
    generalize Real.log (env "c" * t ^ j) = Lg at htX ⊢
    generalize (j : ℝ) / t = X at htX ⊢
    clear_value u1 u2
    simp only [hm, hq, hn] at hU1 hU2 ⊢
    push_cast
    linear_combination (P * V) * ((env "a" + env "b" * Lg + (env "d" + env "e" * Tr) * env "b" * (j : ℝ) * u2) * hU1 -
      ((env "d" + env "e" * Tr) * env "b" * (j : ℝ) * env "f" * u1) * hU2 +
      ((env "a" + env "b" * Lg) * env "f" * u1 * env "e" * Tr) * hrel +
      ((env "a" + env "b" * Lg) * env "f" * u1 * ((l : ℝ) + 1) * env "e") * key +
      ((env "d" + env "e" * Tr) * env "b" * env "f" * u1) * htX)

end

section
open OSR OSR.Calculus

/-- integration.rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerateConstantLogCase over ℝ: its conditions extend those of its parent, proved over ℝ. -/
theorem rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerateConstantLogCase_holds_real_integer_exponents : rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerateConstantLogCase.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerateConstantLogCase.conditions rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerateConstantLogCase.body rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerateConstantLogCase.result rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerateConstantLogCase.integrals
  intro env hc t hF
  exact (show ReductionHolds FieldInterpretation.real "x" rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.conditions rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.body rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.result rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.integrals from rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate_holds_real_integer_exponents) env
    (fun c h => hc c (List.mem_append_left _ h)) t hF

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **3.1.5 #3** with `d f (m + 1) ≠ 0` and `m + r (q + 1) + 1 = 0`, over ℝ: integration by parts. -/
theorem rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate_holds_real_integer_exponents : rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.conditions rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.body
    rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.result rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hW1 : env "d" * env "f" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW2 : env "d" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel0 : env "m" + env "r" * (env "q" + 1) + 1 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "r") (.app2 .add (.var "q") (.int 1)))) (.int 1)) (.int 0)) (by simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkq : intValue? (env "q") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq] at h
  rcases hkr : intValue? (env "r") with _ | r
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkr] at h
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkr, hkn] at h
  have hm : env "m" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have hq : env "q" = (l : ℝ) := (intValue?_eq_some_iff _ _).1 hkq
  have hr : env "r" = (r : ℝ) := (intValue?_eq_some_iff _ _).1 hkr
  have hn : env "n" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have hrel : (k : ℝ) + (r : ℝ) * ((l : ℝ) + 1) + 1 = 0 := by rw [← hm, ← hr, ← hq]; exact hrel0
  have e1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  have e2 : intValue? (env "q" + 1) = some (l + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hq]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.body →
      ((k < 0 → ¬env "f" = 0 ∧ ¬w = 0) ∧ (r < 0 → ¬w = 0) ∧ (l < 0 → ¬env "d" + env "e" * w ^ r = 0)) ∧
        (j < 0 → ¬w = 0) ∧ 0 < env "c" * w ^ j := by
    intro w h
    simpa [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkr, hkn] using h
  have hW1' := hW1
  have hW2' := hW2
  simp only [ne_eq, mul_eq_zero, not_or] at hW1' hW2'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkm, hkr, e2]
    exact ⟨h1, h2, fun h => h3 (by omega)⟩
  · filter_upwards [hF] with w hw
    obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hD w hw
    simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, e1, e2, hkr, hkn, hm1]
    first
      | exact ⟨⟨⟨fun h => h1 (by omega), h2, fun h => h3 (by omega)⟩, h4, h5⟩, hW1', hW2'⟩
      | exact ⟨⟨⟨⟨fun h => h1 (by omega), h2, fun h => h3 (by omega)⟩, h4, h5⟩, hW1'⟩, hW2'⟩
  · simp only [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨⟨hk0, hr0, hl0⟩, -, hc0⟩ := hD t hF.self_of_nhds
    have hΦ' : HasDerivAt (Φ "I1") ((env "f" * t) ^ k * (env "d" + env "e" * t ^ r) ^ (l + 1)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkm, hkr, e2]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.body = (env "f" * t) ^ k * (env "d" + env "e" * t ^ r) ^ l * (env "a" + env "b" * Real.log (env "c" * t ^ j)) := by
      simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate, eval, FieldInterpretation.real, hkm, hkq, hkr, hkn]
    set u1 := (env "d" * env "f" * (env "m" + 1))⁻¹ with hu1_def
    set u2 := (env "d" * (env "m" + 1))⁻¹ with hu2_def
    have hU1 : env "d" * env "f" * (env "m" + 1) * u1 = 1 := by rw [hu1_def]; exact mul_inv_cancel₀ hW1
    have hU2 : env "d" * (env "m" + 1) * u2 = 1 := by rw [hu2_def]; exact mul_inv_cancel₀ hW2
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.result) =
        fun w => (env "f" * w) ^ (k + 1) * (env "d" + env "e" * w ^ r) ^ (l + 1) * (env "a" + env "b" * Real.log (env "c" * w ^ j)) * u1 + -1 * env "b" * env "n" * u2 * Φ "I1" w := by
      funext w
      simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, e1, e2, hkr, hkn, hm1, hu1_def, hu2_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hz : (env "f" * t) ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k < 0
      · exact Or.inl (mul_ne_zero (hk0 h).1 (hk0 h).2)
      · exact Or.inr (by omega)
    have hz0 : (env "f" * t) ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (mul_ne_zero (hk0 h).1 (hk0 h).2)
      · exact Or.inr (by omega)
    have hx : t ≠ 0 ∨ 0 ≤ r := by
      by_cases h : r < 0
      · exact Or.inl (hr0 h)
      · exact Or.inr (by omega)
    have hDz : (env "d" + env "e" * t ^ r) ≠ 0 ∨ 0 ≤ l + 1 := by
      by_cases h : l < 0
      · exact Or.inl (hl0 h)
      · exact Or.inr (by omega)
    have hDz0 : (env "d" + env "e" * t ^ r) ≠ 0 ∨ 0 ≤ l := by
      by_cases h : l < 0
      · exact Or.inl (hl0 h)
      · exact Or.inr (by omega)
    have key : (r : ℝ) * t ^ (r - 1) * t = (r : ℝ) * t ^ r := by
      rcases em (r = 0) with h0 | h0
      · subst h0; simp
      · have h' : t ≠ 0 ∨ 0 ≤ r - 1 := by
          by_cases h : r < 0
          · exact Or.inl (hr0 h)
          · exact Or.inr (by omega)
        rw [show t ^ r = t ^ (r - 1) * t by rw [← Toolkit.zpow_add_one_of _ _ h', sub_add_cancel]]
        ring
    have hd1 : HasDerivAt (fun w => (env "a" + env "b" * Real.log (env "c" * w ^ j))) (env "b" * ((j : ℝ) / t)) t :=
      ((Toolkit.hasDerivAt_log_monomial _ t j hc0).const_mul _).const_add _
    have hFd : HasDerivAt (fun w => (env "f" * w) ^ (k + 1)) (((k + 1 : ℤ) : ℝ) * (env "f" * t) ^ (k + 1 - 1) * (env "f" * 1)) t :=
      HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hz) ((hasDerivAt_id' t).const_mul (env "f"))
    have hin : HasDerivAt (fun w => (env "d" + env "e" * w ^ r)) (env "e" * ((r : ℝ) * t ^ (r - 1))) t :=
      ((hasDerivAt_zpow r t hx).const_mul (env "e")).const_add (env "d")
    have hDd := HasDerivAt.comp t (hasDerivAt_zpow (l + 1) _ hDz) hin
    refine ((((hFd.mul hDd).mul hd1).mul_const u1).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right, Pi.mul_apply]
    rw [Toolkit.zpow_add_one_of _ _ hz0, Toolkit.zpow_add_one_of _ _ hDz0]
    have htX := mul_intCast_div_self_of_monomial_pos _ t j hc0
    generalize (env "f" * t) ^ k = P
    generalize (env "d" + env "e" * t ^ r) ^ l = V
    generalize t ^ (r - 1) = R at key ⊢
    generalize t ^ r = Tr at key ⊢
    generalize Real.log (env "c" * t ^ j) = Lg at htX ⊢
    generalize (j : ℝ) / t = X at htX ⊢
    clear_value u1 u2
    simp only [hm, hq, hn] at hU1 hU2 ⊢
    push_cast
    linear_combination (P * V) * ((env "a" + env "b" * Lg + (env "d" + env "e" * Tr) * env "b" * (j : ℝ) * u2) * hU1 -
      ((env "d" + env "e" * Tr) * env "b" * (j : ℝ) * env "f" * u1) * hU2 +
      ((env "a" + env "b" * Lg) * env "f" * u1 * env "e" * Tr) * hrel +
      ((env "a" + env "b" * Lg) * env "f" * u1 * ((l : ℝ) + 1) * env "e") * key +
      ((env "d" + env "e" * Tr) * env "b" * env "f" * u1) * htX)

end

section
open OSR OSR.Calculus

/-- integration.rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3NondegenerateConstantLogCase over ℝ: its conditions extend those of its parent, proved over ℝ. -/
theorem rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3NondegenerateConstantLogCase_holds_real_integer_exponents : rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3NondegenerateConstantLogCase.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3NondegenerateConstantLogCase.conditions rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3NondegenerateConstantLogCase.body rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3NondegenerateConstantLogCase.result rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3NondegenerateConstantLogCase.integrals
  intro env hc t hF
  exact (show ReductionHolds FieldInterpretation.real "x" rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.conditions rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.body rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.result rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.integrals from rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate_holds_real_integer_exponents) env
    (fun c h => hc c (List.mem_append_left _ h)) t hF

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 3.1.4 #2: raising `q` by 1. -/
theorem rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.conditions
      rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.body rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.result
      rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, hn1, ⟨⟨hn2, hn3⟩, hn4⟩, hn5, hn6⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := lc.ln_ne _ hbe.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * P.pow x r) (q + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => f * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => d + e * P.pow v r)
    hd1.self_of_nhds (((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbe.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hbd.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _)).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * P.pow t r) (q + 1) = P.pow (d + e * P.pow t r) q * (d + e * P.pow t r)
    ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hd1 hd2 h1 hp1 hp2
  generalize P.pow (d + e * P.pow t r) (q + 1) = W1 at *
  generalize P.pow (d + e * P.pow t r) q = W2 at *
  generalize P.pow (f * t) (m + 1) = W3 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (f * t) m = W4 at *
  generalize P.pow t r = W5 at *
  generalize P.pow t n = W6 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : d + e * W5 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate_holds_real : rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real

/-- 3.1.4 #2: raising `q` by 1. -/
theorem rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerateConstantLogCase_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerateConstantLogCase.conditions
      rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerateConstantLogCase.body rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerateConstantLogCase.result
      rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerateConstantLogCase.integrals := by
  intro env hcs t hF
  simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerateConstantLogCase, rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "ConditionHoldsWithPowers" = ConditionHoldsWithPowers, env "Lp37LogConstant" = Lp37LogConstant, env "a" = a, env
    "b" = b, env "c" = c, env "d" = d, env "e" = e, env "env" = env, env "f" = f, env "m" = m, env
    "n" = n, env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, hn1, ⟨⟨hn2, hn3⟩, hn4⟩, ⟨hn5, hn6⟩, -⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := lc.ln_ne _ hbe.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * P.pow x r) (q + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => f * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => d + e * P.pow v r)
    hd1.self_of_nhds (((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbe.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hbd.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _)).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * P.pow t r) (q + 1) = P.pow (d + e * P.pow t r) q * (d + e * P.pow t r)
    ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hd1 hd2 h1 hp1 hp2
  generalize P.pow (d + e * P.pow t r) (q + 1) = W1 at *
  generalize P.pow (d + e * P.pow t r) q = W2 at *
  generalize P.pow (f * t) (m + 1) = W3 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (f * t) m = W4 at *
  generalize P.pow t r = W5 at *
  generalize P.pow t n = W6 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : d + e * W5 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerateConstantLogCase_holds_real : rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerateConstantLogCase.HoldsForAllExponents .real :=
  rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerateConstantLogCase_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real

/-- 3.1.5 #3: raising `q` by 1. -/
theorem rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.conditions
      rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.body rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.result
      rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, hn1, ⟨⟨hn2, hn3⟩, hn4⟩, hn5, hn6⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := lc.ln_ne _ hbe.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * P.pow x r) (q + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => f * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => d + e * P.pow v r)
    hd1.self_of_nhds (((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbe.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hbd.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _)).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * P.pow t r) (q + 1) = P.pow (d + e * P.pow t r) q * (d + e * P.pow t r)
    ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hd1 hd2 h1 hp1 hp2
  generalize P.pow (d + e * P.pow t r) (q + 1) = W1 at *
  generalize P.pow (d + e * P.pow t r) q = W2 at *
  generalize P.pow (f * t) (m + 1) = W3 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (f * t) m = W4 at *
  generalize P.pow t r = W5 at *
  generalize P.pow t n = W6 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : d + e * W5 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate_holds_real : rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.HoldsForAllExponents .real :=
  rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real

/-- 3.1.5 #3: raising `q` by 1. -/
theorem rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3NondegenerateConstantLogCase_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3NondegenerateConstantLogCase.conditions
      rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3NondegenerateConstantLogCase.body rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3NondegenerateConstantLogCase.result
      rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3NondegenerateConstantLogCase.integrals := by
  intro env hcs t hF
  simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3NondegenerateConstantLogCase, rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "ConditionHoldsWithPowers" = ConditionHoldsWithPowers, env "Lp37LogConstant" = Lp37LogConstant, env "a" = a, env
    "b" = b, env "c" = c, env "d" = d, env "e" = e, env "env" = env, env "f" = f, env "m" = m, env
    "n" = n, env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, hn1, ⟨⟨hn2, hn3⟩, hn4⟩, ⟨hn5, hn6⟩, -⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := lc.ln_ne _ hbe.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * P.pow x r) (q + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => f * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => d + e * P.pow v r)
    hd1.self_of_nhds (((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbe.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hbd.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _)).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * P.pow t r) (q + 1) = P.pow (d + e * P.pow t r) q * (d + e * P.pow t r)
    ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hd1 hd2 h1 hp1 hp2
  generalize P.pow (d + e * P.pow t r) (q + 1) = W1 at *
  generalize P.pow (d + e * P.pow t r) q = W2 at *
  generalize P.pow (f * t) (m + 1) = W3 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (f * t) m = W4 at *
  generalize P.pow t r = W5 at *
  generalize P.pow t n = W6 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : d + e * W5 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3NondegenerateConstantLogCase_holds_real : rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3NondegenerateConstantLogCase.HoldsForAllExponents .real :=
  rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3NondegenerateConstantLogCase_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real

end

end OSR.Rubi
