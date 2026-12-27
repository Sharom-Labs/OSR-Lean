module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Toolkit.ExpressionAbbreviations
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LogarithmCutValues
import OSR.Toolkit.MonomialDerivatives

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- ∫ (d x)^m (a + b log(c x^n)), when d (m + 1) ≠ 0 -/
def rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:4"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.var "d") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2))) (.int (-1)))))
  independent := ["a", "b", "c", "d", "m", "n"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0),
    .ne (.app2 .mul (.var "d") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2))) (.int 0)]
  priority := 9132
  description := "∫ (d x)^m (a + b log(c x^n)), when d (m + 1) ≠ 0"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:4" "3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m#4"

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate` over ℝ in the extension. -/
theorem rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate_holds_real_with_heads_aux (P : FractionalPower.PowerExtension FieldInterpretation.real) (K : FractionalPower.PowerDerivativeLaws FieldInterpretation.real P) :
    FractionalPower.AntiderivativeHoldsForAllExponents FieldInterpretation.real P "x" rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.conditions rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.body
      rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate, FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d,
    env "m" = m, env "n" = n at *
  simp only [FieldInterpretation.real] at *
  obtain ⟨-, ⟨hd, hm⟩, -, h2⟩ := hcs
  obtain ⟨hD, hN, hL⟩ := hF
  have hD0 := hD.self_of_nhds; have hN0 := hN.self_of_nhds; have hL0 := hL.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have ht := K.ne_zero _ _ hN0
  have hcn : c ≠ 0 := by rintro rfl; simp at hL0
  have hTn : P.pow t n ≠ 0 := by rintro h; rw [h] at hL0; simp at hL0
  refine ⟨⟨⟨⟨hD.mono fun v hv => K.defined_add_one hv, hN, hL⟩, Or.inl ⟨hd, hm⟩⟩,
    hD.mono fun v hv => K.defined_add_one hv, Or.inl ⟨hd, h2⟩⟩, ?_⟩
  have hi1 := K.mul_pow_neg_one (mul_ne_zero hd hm)
  have hi2 := K.mul_pow_neg_one (mul_ne_zero hd h2)
  have D1 := K.hasDerivAt_const_mul_pow_sub_one (c := d) (K.defined_add_one hD0)
  have L := ((K.hasDerivAt_pow_sub_one hN0).const_mul c).log (mul_ne_zero hcn hTn)
  convert (((D1.mul ((L.const_mul b).const_add a)).mul_const (P.pow (d * (m + 1)) (-1))).add
    (((D1.const_mul (b * n)).mul_const (P.pow (d * P.pow (m + 1) 2) (-1))).neg)) using 1
  generalize P.pow (d * (m + 1)) (-1) = Di1 at hi1 ⊢
  generalize P.pow (d * P.pow (m + 1) 2) (-1) = Di2 at hi2 ⊢
  rw [K.pow_two] at hi2
  simp only [add_sub_cancel_right]
  rw [K.pow_add_one m hDn]
  rw [K.pow_eq_sub_one_mul n ht] at hTn ⊢
  have hT1 : P.pow t (n - 1) ≠ 0 := left_ne_zero_of_mul hTn
  rw [show c * (n * P.pow t (n - 1)) / (c * (P.pow t (n - 1) * t)) = n / t by field_simp]
  generalize Real.log (c * (P.pow t (n - 1) * t)) = Lg
  generalize P.pow (d * t) m = U
  field_simp
  linear_combination (-(U * (a + b * Lg)) - U * b * n * d * (m + 1) * Di2) * hi1 + (U * b * n * d * Di1) * hi2

theorem rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate_holds_real : rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate_holds_real_with_heads_aux FractionalPower.PowerExtension.real FractionalPower.PowerDerivativeLaws.real

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

noncomputable def rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment (s : String) : ℂ := if s="m" then 0 else 1

/-- counterexample: The source is defined near −1, but the boundary values of the proposed primitive above and below the branch cut differ. -/
theorem rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate_not_holds_complex_integer_exponents : ¬ rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.Holds .complex := by
  intro valid
  have guard : ∀ c ∈ rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.conditions, c.Holds FieldInterpretation.complex rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment := by
    norm_num [rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.complex, rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment, Complex.I_sq]
  have source : ∀ᶠ u in 𝓝 (-1:ℂ), Defined FieldInterpretation.complex (Function.update rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment "x" u) rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with u hu
    norm_num [rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment, hu]
  have hc := (valid rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment guard _ source).2.continuousAt
  norm_num [rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate, eval, FieldInterpretation.complex, rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment, Complex.I_sq] at hc
  let P (p : ℂ × ℂ) := p.1 * (1 + p.2) + -p.1
  have eq := Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) hc
  dsimp only [P] at eq
  apply mul_ne_zero (show (Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
  linear_combination (-1/2:ℂ)*eq

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open OSR.Toolkit

def rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment (s : String) : ℂ := if s="n" ∨ s="b" ∨ s="d" ∨ s="c" ∨ s="a" then 1 else 0

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedForm with NeQ[Multiply[d, Add[m, 1]], 0] (numerically checked) -/
def rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:3"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "d", "m", "n"]
  conditions := [.ne (.var "m") (.int (-1)),
    .eq (.app2 .add (.app2 .mul (.var "a") (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n"))) (.int 0),
    .ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 9016
  description := "rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedForm with NeQ[Multiply[d, Add[m, 1]], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:3" "3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m#3"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open OSR.Toolkit

/-- counterexample: At −1 the source is defined on a neighbourhood. The complex logarithm has limiting values πi and −πi on the two lips. The resulting primitive takes different limiting values there. -/
theorem rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate_not_holds_complex_integer_exponents : ¬ rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.Holds .complex := by
  have cs : ∀ g ∈ rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.conditions, g.Holds FieldInterpretation.complex rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment := by
    norm_num [rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate, rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment, Condition.Holds, Defined, eval, FieldInterpretation.complex]
  have dom : ∀ᶠ w in 𝓝 (-1:ℂ), Defined FieldInterpretation.complex (Function.update rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment "x" w) rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with w hw
    norm_num [rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate, rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.complex, hw]
  intro valid
  have hc := (valid rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment cs _ dom).2.continuousAt
  norm_num [rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate, rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment,assignmentWithIntegralValues, eval, FieldInterpretation.complex] at hc
  let P (p : ℂ × ℂ) := p.1 * p.2
  have eq := Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) hc
  dsimp only [P] at eq
  have nonzero := mul_ne_zero (show (Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
  generalize (Real.pi:ℂ)*Complex.I = u at eq nonzero
  apply nonzero
  linear_combination (-1/2:ℂ)*eq

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **3.1.2 #3** with `d (m + 1) ≠ 0` and `a (m + 1) = b n`, over ℝ: the derivative of
`b (d x)^(m+1) log (c xⁿ) / (d (m + 1))` is `(d x)^m (b log (c xⁿ) + b n/(m + 1))`. -/
theorem rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate_holds_real_integer_exponents : rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.conditions rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.body rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.result
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hW : env "d" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "a" * (env "m" + 1) + -1 * env "b" * env "n" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "a") (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n"))) (.int 0)) (by simp [rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  rcases hkm : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn] at h
  have h_m : env "m" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have h_n : env "n" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have e1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.body →
      (k < 0 → ¬env "d" = 0 ∧ ¬w = 0) ∧ (j < 0 → ¬w = 0) ∧ 0 < env "c" * w ^ j := by
    intro w h
    simpa [rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn] using h
  have hW' := hW
  simp only [ne_eq, mul_eq_zero, not_or] at hW'
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3⟩ := hD w hw
    simp [rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, e1, hkn, hm1]
    first
      | exact ⟨⟨fun h => h1 (by omega), h2, h3⟩, hW'⟩
      | exact ⟨⟨⟨fun h => h1 (by omega), h2, h3⟩, hW'⟩, hW'⟩
  · obtain ⟨hk0, -, hc0⟩ := hD t hF.self_of_nhds
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.body =
        (env "d" * t) ^ k * (env "a" + env "b" * Real.log (env "c" * t ^ j)) := by
      simp [rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate, eval, FieldInterpretation.real, hkm, hkn]
    set u := (env "d" * (env "m" + 1))⁻¹ with hu_def
    have hU : env "d" * (env "m" + 1) * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    have hfun : (fun w => eval FieldInterpretation.real (Function.update env "x" w) rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.result) =
        fun w => env "b" * (env "d" * w) ^ (k + 1) * Real.log (env "c" * w ^ j) * u := by
      funext w
      simp [rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate, eval, FieldInterpretation.real, e1, hkn, hm1, hu_def]
    rw [hfun, hEF]
    have hz : env "d" * t ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k < 0
      · exact Or.inl (mul_ne_zero (hk0 h).1 (hk0 h).2)
      · exact Or.inr (by omega)
    have hz0 : env "d" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (mul_ne_zero (hk0 h).1 (hk0 h).2)
      · exact Or.inr (by omega)
    have hlog : HasDerivAt (fun w => Real.log (env "c" * w ^ j)) ((j : ℝ) / t) t :=
      Toolkit.hasDerivAt_log_monomial _ t j hc0
    have hP : HasDerivAt (fun w => (env "d" * w) ^ (k + 1)) (((k + 1 : ℤ) : ℝ) * (env "d" * t) ^ (k + 1 - 1) * (env "d" * 1)) t :=
      HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hz) ((hasDerivAt_id' t).const_mul (env "d"))
    refine ((((hP.const_mul (env "b")).mul hlog).mul_const u)).congr_deriv ?_
    simp only [add_sub_cancel_right]
    rw [Toolkit.zpow_add_one_of _ _ hz0]
    have htX := mul_intCast_div_self_of_monomial_pos _ t j hc0
    generalize (env "d" * t) ^ k = P
    generalize Real.log (env "c" * t ^ j) = Lg
    generalize (j : ℝ) / t = X at htX ⊢
    clear_value u
    simp only [h_m, h_n] at hU hrel ⊢
    push_cast
    linear_combination P * ((env "b" * Lg + env "a") * hU + (env "b" * env "d" * u) * htX - (u * env "d") * hrel)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate_holds_real_integer_exponents : rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.conditions rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.body rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.result
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hN0 := hc (.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, h2] at hN0
  have hN1 := hc (.ne (.app2 .mul (.var "d") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2))) (.int 0)) (by simp [rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, h2] at hN1
  rcases hk_m : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m] at h
  have h_m : env "m" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hk_m
  rcases hk_n : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m, hk_n] at h
  have h_n : env "n" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have e1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    simp [rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hk_m, hk_n, hm1] at hw
    simp [rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hk_n, e1, h2, hm1, hN0, hN1]
    first | exact ⟨⟨⟨fun h => (hw.1 (by omega)).2, hw.2.1, hw.2.2⟩, fun h => (hw.1 (by omega)).2⟩⟩ | exact ⟨⟨fun h => (hw.1 (by omega)).2, hw.2.1, hw.2.2⟩, fun h => (hw.1 (by omega)).2⟩
  · have hw := hF.self_of_nhds
    simp [rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hk_m, hk_n, hm1] at hw
    have hpos : 0 < env "c" * t ^ j := by first | exact hw.2.2 | exact hw.2 | tauto
    have hY0 : env "d" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · left
        have h' := hw.1 h
        first | exact h' | exact mul_ne_zero h'.1 h'.2 | tauto
      · right; omega
    have hY1 : env "d" * t ≠ 0 ∨ 0 ≤ k + 1 := by
      rcases hY0 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hL := Toolkit.hasDerivAt_log_monomial _ t j hpos
    have hZ := Toolkit.mul_intCast_div_self_of_monomial_pos _ t j hpos
    set W1 := (env "d" * (env "m" + 1))⁻¹ with hW1_def
    set W2 := (env "d" * (env "m" + 1) ^ 2)⁻¹ with hW2_def
    have hU1 : env "d" * (env "m" + 1) * W1 = 1 := by rw [hW1_def]; exact mul_inv_cancel₀ (by simpa using hN0)
    have hU2 : env "d" * (env "m" + 1) ^ 2 * W2 = 1 := by rw [hW2_def]; exact mul_inv_cancel₀ (by simpa using hN1)
    have hfun : (fun w => eval FieldInterpretation.real (Function.update env "x" w) rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.result) =
        fun w => (env "d" * w) ^ (k + 1) * (env "a" + env "b" * Real.log (env "c" * w ^ j)) * W1 +
          -1 * env "b" * env "n" * (env "d" * w) ^ (k + 1) * W2 := by
      funext w
      simp [rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate, eval, FieldInterpretation.real, hk_n, e1, h2, hm1, hW1_def, hW2_def, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    have hY := HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hY1) ((hasDerivAt_id' t).const_mul (env "d"))
    have hA := (hL.const_mul (env "b")).const_add (env "a")
    refine (((hY.mul hA).mul_const W1).add ((hY.const_mul (-1 * env "b" * env "n")).mul_const W2)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.body =
        (env "d" * t) ^ k * (env "a" + env "b" * Real.log (env "c" * t ^ j)) := by
      simp [rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate, eval, FieldInterpretation.real, hk_m, hk_n]
    rw [hEF, Toolkit.real_zpow_succ_of _ _ hY0]
    generalize (j : ℝ) / t = Z at hZ ⊢
    generalize (env "d" * t) ^ k = Em
    generalize Real.log (env "c" * t ^ j) = L
    clear_value W1 W2
    simp only [h_m, h_n] at hU1 hU2 ⊢
    push_cast
    linear_combination (Em * W1 * env "b" * env "d") * hZ +
      (Em * (L * env "b" + env "a") + Em * env "b" * env "d" * (j : ℝ) * ((k : ℝ) + 1) * W2) * hU1 +
      (-Em * env "b" * env "d" * (j : ℝ) * W1) * hU2

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 3.1.2 #3: closed form. -/
theorem rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.conditions
      rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.body rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hn1, he1, hn2, hn3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, ?_⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _))).mul_const _).congr_deriv ?_
  have hp1 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hd1 hp1
  generalize P.pow (d * t) (m + 1) = W1 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (d * t) m = W2 at *
  generalize P.pow t n = W3 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate_holds_real : rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real

end

end OSR.Rubi
