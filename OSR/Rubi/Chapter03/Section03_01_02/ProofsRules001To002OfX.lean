module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Toolkit.ExpressionAbbreviations
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LogarithmCutValues
import OSR.Toolkit.MonomialDerivatives

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

noncomputable def rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate.sampleAssignment (s : String) : ℂ := if s="m" then 0 else 1

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- ∫ (a + b log(c x^n))/x, when 2 b n ≠ 0 -/
def rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:1"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "n")) (.int (-1))))
  independent := ["a", "b", "c", "n"]
  conditions := [.ne (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "n")) (.int 0)]
  priority := 9131
  description := "∫ (a + b log(c x^n))/x, when 2 b n ≠ 0"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:1" "3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m#1"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

/-- counterexample: The source is defined near −1, but the boundary values of the proposed primitive above and below the branch cut differ. -/
theorem rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate_not_holds_complex_integer_exponents : ¬ rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate.Holds .complex := by
  intro valid
  have guard : ∀ c ∈ rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate.conditions, c.Holds FieldInterpretation.complex rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate.sampleAssignment := by
    norm_num [rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.complex, rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate.sampleAssignment, Complex.I_sq]
  have source : ∀ᶠ u in 𝓝 (-1:ℂ), Defined FieldInterpretation.complex (Function.update rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate.sampleAssignment "x" u) rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with u hu
    norm_num [rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate.sampleAssignment, hu]
  have hc := (valid rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate.sampleAssignment guard _ source).2.continuousAt
  norm_num [rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate, eval, FieldInterpretation.complex, rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate.sampleAssignment, Complex.I_sq] at hc
  let P (p : ℂ × ℂ) := (1 + p.2) ^ 2 * (1 / 2)
  have eq := Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) hc
  dsimp only [P] at eq
  apply mul_ne_zero (show (Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
  linear_combination (1/2:ℂ)*eq

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:2"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.var "n")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.var "x") (.var "p")))]
  substs := [("I1", (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.ne (.app2 .mul (.var "b") (.var "n")) (.int 0)]
  priority := 19644
  description := "RUBI 3.1.2 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:2" "3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m#2"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate_holds_real_integer_exponents : rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.Holds .real := by
  show SubstitutionHolds FieldInterpretation.real "x" rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.conditions
    rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.body rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.result rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.integrals
    rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.substs
  intro env hc t hF
  have hbn : env "b" * env "n" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "b") (.var "n")) (.int 0))
      (by simp [rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkn : intValue? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkn] at h
  rcases hkp : intValue? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkn, hkp] at h
  have hn : env "n" = (n : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have ivm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.body ↔
      (n < 0 → w ≠ 0) ∧ 0 < env "c" * w ^ n ∧
      (p < 0 → env "a" + env "b" * Real.log (env "c" * w ^ n) ≠ 0) ∧ w ≠ 0 := by
    intro w
    simp [rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkn, hkp, ivm1]
    tauto
  have ht := (hD t).1 hF.self_of_nhds
  have hnear : ∀ᶠ u : ℝ in 𝓝 (env "a" + env "b" * Real.log (env "c" * t ^ n)),
      p < 0 → u ≠ 0 := by
    by_cases hp : p < 0
    · filter_upwards [eventually_ne_nhds (ht.2.2.1 hp)] with u hu
      exact fun _ => hu
    · exact Eventually.of_forall fun _ h => (hp h).elim
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards [hF] with w hw
      intro g hg
      simp only [rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      have h := (hD w).1 hw
      simpa [Defined, eval, FieldInterpretation.real, hkn] using ⟨h.1, h.2.1⟩
    · simpa [rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate, substitutedValueAt, List.lookup, Defined, eval, FieldInterpretation.real, hkn, hkp]
        using hnear
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithSubstitutedIntegralValues, ivm1, hbn]
    · simp only [rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1")
          ((env "a" + env "b" * Real.log (env "c" * t ^ n)) ^ p)
          (env "a" + env "b" * Real.log (env "c" * t ^ n)) := by
        simpa [rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate, substitutedValueAt, List.lookup, eval, FieldInterpretation.real, hkn, hkp] using hΦ
      have hG : HasDerivAt (fun w => env "a" + env "b" * Real.log (env "c" * w ^ n))
          (env "b" * ((n : ℝ) / t)) t :=
        ((Toolkit.hasDerivAt_log_monomial (env "c") t n ht.2.1).const_mul
          (env "b")).const_add (env "a")
      have h := (hΦ'.comp t hG).const_mul (env "b" * env "n")⁻¹
      have hfun : (fun w => eval FieldInterpretation.real
          (assignmentWithSubstitutedIntegralValues FieldInterpretation.real env (rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.integrals.map (·.1))
            rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.substs Φ "x" w) rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.result) =
          fun w => (env "b" * env "n")⁻¹ * Φ "I1"
            (env "a" + env "b" * Real.log (env "c" * w ^ n)) := by
        funext w
        simp [rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate, assignmentWithSubstitutedIntegralValues, substitutedValueAt, List.lookup, eval, FieldInterpretation.real, hkn, ivm1]
      rw [hfun]
      apply h.congr_deriv
      simp [rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate, eval, FieldInterpretation.real, hkn, hkp, ivm1]
      rw [hn] at hbn ⊢
      have hnb : (n : ℝ) * env "b" ≠ 0 := by simpa [mul_comm] using hbn
      field_simp [hbn, hnb, ht.2.2.2]
      apply (div_eq_iff hnb).2
      ring

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- The nonzero denominator does not remove the logarithm's branch cut. -/
theorem rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate_not_holds_complex_integer_exponents : ¬ rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.Holds .complex := by
  show ¬ SubstitutionHolds FieldInterpretation.complex "x" rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.conditions
    rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.body rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.result rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.integrals
    rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.substs
  let env : String → ℂ := fun s => if s = "b" ∨ s = "c" ∨ s = "n" then 1 else 0
  have hc : ∀ c ∈ rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.conditions, c.Holds FieldInterpretation.complex env := by
    simp [rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.complex, env]
  have hF : ∀ᶠ v : ℂ in 𝓝 (-1 : ℂ),
      Defined FieldInterpretation.complex (Function.update env "x" v) rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1 : ℂ) ≠ 0)] with v hv
    simp [rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate, Defined, eval, FieldInterpretation.complex, env, Toolkit.intValue_complex_zero, Toolkit.intValue_complex_one, Toolkit.intValue_complex_neg_one, hv]
  intro h
  let Φ : String → ℂ → ℂ := fun _ w => w
  have hΦ : ∀ i ∈ rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.integrals, HasDerivAt (Φ i.1)
      (eval FieldInterpretation.complex (Function.update env "x"
        (substitutedValueAt FieldInterpretation.complex env rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.substs "x" i.1 (-1))) i.2)
      (substitutedValueAt FieldInterpretation.complex env rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.substs "x" i.1 (-1)) := by
    simp [rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate, Φ, substitutedValueAt, List.lookup, eval, FieldInterpretation.complex, env, Toolkit.intValue_complex_zero, Toolkit.intValue_complex_one]
    exact hasDerivAt_id' _
  have hderiv := ((h env hc (-1) hF).2 Φ hΦ).2
  have hfun : (fun v => eval FieldInterpretation.complex
      (assignmentWithSubstitutedIntegralValues FieldInterpretation.complex env (rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.integrals.map (·.1))
        rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.substs Φ "x" v) rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.result) = Complex.log := by
    funext v
    simp [rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate, assignmentWithSubstitutedIntegralValues, substitutedValueAt, List.lookup, eval, FieldInterpretation.complex, env, Φ, Toolkit.intValue_complex_one, Toolkit.intValue_complex_neg_one]
  rw [hfun] at hderiv
  have hne : (fun (_ l : ℂ) => l) (-1) (Real.pi * Complex.I) ≠
      (fun (_ l : ℂ) => l) (-1) (-(Real.pi * Complex.I)) := by
    intro heq
    have him := congrArg Complex.im heq
    simp at him
    linarith [Real.pi_pos]
  exact not_continuousAt_comp_log_of_jump (fun _ l => l) (by fun_prop) hne hderiv.continuousAt

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate_holds_real_integer_exponents : rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate.conditions rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate.body rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate.result
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hN0 := hc (.ne (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "n")) (.int 0)) (by simp [rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, h2] at hN0
  rcases hk_n : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_n] at h
  have h_n : env "n" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    simp [rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hk_n, hm1] at hw
    simp [rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hk_n, h2, hm1, hN0]
    first | exact hw.1 | exact hw.1.2 | tauto
  · have hw := hF.self_of_nhds
    simp [rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hk_n, hm1] at hw
    have hpos : 0 < env "c" * t ^ j := by first | exact hw.1 | exact hw.1.2 | tauto
    have ht0 : t ≠ 0 := by first | exact hw.2 | tauto
    have hL := Toolkit.hasDerivAt_log_monomial _ t j hpos
    have hfun : (fun w => eval FieldInterpretation.real (Function.update env "x" w) rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate.result) =
        fun w => (env "a" + env "b" * Real.log (env "c" * w ^ j)) ^ 2 * (2 * env "b" * env "n")⁻¹ := by
      funext w
      simp [rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate, eval, FieldInterpretation.real, hk_n, h2, hm1]
    rw [hfun]
    refine ((((hL.const_mul (env "b")).const_add (env "a")).pow 2).mul_const _).congr_deriv ?_
    simp [rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedFormNondegenerate, eval, FieldInterpretation.real, hk_n, hm1]
    simp only [h_n] at *
    obtain ⟨hb, hj⟩ := hN0
    have hb' : env "b" * (env "b")⁻¹ = 1 := mul_inv_cancel₀ hb
    have hj' : (j : ℝ) * (j : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hj
    have ht' : t * t⁻¹ = 1 := mul_inv_cancel₀ ht0
    rw [div_eq_mul_inv]
    generalize env "a" + env "b" * Real.log (env "c" * t ^ j) = A
    linear_combination (A * t⁻¹) * ((j : ℝ) * (j : ℝ)⁻¹) * hb' + (A * t⁻¹) * hj'

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 3.1.2 #2: rewriting as another integral. -/
theorem rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.conditions
      rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.body rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.result
      rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.integrals rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := lc.ln_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (a + b * I.ln (c * P.pow t n)), P.powDefined x p :=
    K.defined_nhds _ _ hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => a + b * I.ln (c * P.pow v n)) h1
    (((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbb.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _)).const_mul _).congr_deriv ?_
  clear hu1 hba hbb hbc hbd h1
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W1 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t n = W2 at *
  generalize hz3 : a + b * ln1 = z3 at *
  field_simp
  subst hz3
  grind

theorem rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate_holds_real : rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real

end

end OSR.Rubi
