module

public import OSR.Calculus
public import OSR.Rubi.Chapter01.Section01_01_01_01.StatedRules002To037AndVersion4_16Rules001To005
import OSR.FractionalPower.Semantics
import OSR.IntegrationFindings
import OSR.Toolkit.BinomialConditions
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Section 1.1.1.1, about the statements of its rules: the power rule

Lemmas that other sections can use go in `OSR/Toolkit`, stated without a rule. -/

namespace OSR.Toolkit

section
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
open OSR OSR.Calculus OSR.Toolkit OSR.Rubi OSR.IntegrationFindings Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- `∫ x^m = x^(m+1)/(m+1)` for `m ≠ -1`, in any interpretation.  The
integrand is defined only where `m` takes an integer value. -/
theorem _root_.OSR.Rubi.rubi01_01_01_01Version4_16Rule002XPowerClosedForm_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_01_01_01Version4_16Rule002XPowerClosedForm.conditions rubi01_01_01_01Version4_16Rule002XPowerClosedForm.body rubi01_01_01_01Version4_16Rule002XPowerClosedForm.result := by
  intro env hc t hF
  have hm : env "m" ≠ -1 := by
    have h := hc (conditionNotMinusOne "m") (by simp [rubi01_01_01_01Version4_16Rule002XPowerClosedForm])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hk : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_01_01Version4_16Rule002XPowerClosedForm, Defined, eval, string_m_ne_x, hk] at h
  have hmk : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk
  have hk1 : I.toInt? (env "m" + 1) = some (k + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hmk]; push_cast; ring)
  have hm1 : env "m" + 1 ≠ 0 := fun h => hm (by linear_combination h)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_01_01_01Version4_16Rule002XPowerClosedForm.body ↔ (k < 0 → w ≠ 0) := by
    intro w
    simp [rubi01_01_01_01Version4_16Rule002XPowerClosedForm, Defined, eval, string_m_ne_x, hk]
  have hDG : ∀ w, Defined I (Function.update env "x" w) rubi01_01_01_01Version4_16Rule002XPowerClosedForm.result ↔
      (k + 1 < 0 → w ≠ 0) := by
    intro w
    simp [rubi01_01_01_01Version4_16Rule002XPowerClosedForm, Defined, eval, exponentPlusOne, string_m_ne_x, hk1, toInt_neg_one, hm1]
  have hE : ∀ w, eval I (Function.update env "x" w) rubi01_01_01_01Version4_16Rule002XPowerClosedForm.result =
      w ^ (k + 1) * (env "m" + 1)⁻¹ := by
    intro w
    simp [rubi01_01_01_01Version4_16Rule002XPowerClosedForm, eval, exponentPlusOne, string_m_ne_x, hk1, toInt_neg_one]
  have hEF : eval I (Function.update env "x" t) rubi01_01_01_01Version4_16Rule002XPowerClosedForm.body = t ^ k := by
    simp [rubi01_01_01_01Version4_16Rule002XPowerClosedForm, eval, string_m_ne_x, hk]
  have ht := (hD t).1 hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact (hDG w).2 fun h => (hD w).1 hw (by omega)
  · have hne : t ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k + 1 < 0
      · exact Or.inl (ht (by omega))
      · exact Or.inr (by omega)
    have hfun : (fun w => eval I (Function.update env "x" w) rubi01_01_01_01Version4_16Rule002XPowerClosedForm.result) =
        fun w => w ^ (k + 1) * (env "m" + 1)⁻¹ := funext hE
    rw [hEF, hfun]
    refine ((hasDerivAt_zpow (k + 1) t hne).mul_const _).congr_deriv ?_
    have h0 : (k : 𝕜) + 1 ≠ 0 := by rw [← hmk]; exact hm1
    rw [add_sub_cancel_right, hmk]
    push_cast
    rw [mul_comm ((k : 𝕜) + 1) (t ^ k), mul_inv_cancel_right₀ h0]

end

end OSR.Toolkit
