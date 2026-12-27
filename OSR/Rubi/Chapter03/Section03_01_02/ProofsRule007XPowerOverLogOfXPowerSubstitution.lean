module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_02.StatedRules001To011
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:7"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app1 .ln (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))))]
  substs := [("I1", (.pow (.var "x") (.var "n")))]
  independent := ["c", "m", "n"]
  conditions := [.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.var "n") (.int 0)]
  priority := 19390
  description := "RUBI 3.1.2 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:7" "3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m#7"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate_holds_real_integer_exponents : rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.Holds .real := by
  show SubstitutionHolds FieldInterpretation.real "x" rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.conditions
    rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.body rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.result rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.integrals
    rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.substs
  intro env hc t hF
  have hne : env "n" ≠ 0 := by
    have h := hc (.ne (.var "n") (.int 0)) (by simp [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have heq : env "m" = env "n" - 1 := by
    have h := hc (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))
      (by simp [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval, sub_eq_add_neg] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkn : intValue? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn] at h
  have hm : env "m" = (m : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have hn : env "n" = (n : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have hmn : m = n - 1 := by
    have h : (m : ℝ) = (n : ℝ) - 1 := by simpa [hm, hn] using heq
    exact_mod_cast h
  have ivm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.body ↔
      (m < 0 → w ≠ 0) ∧ (n < 0 → w ≠ 0) ∧ 0 < env "c" * w ^ n ∧
        Real.log (env "c" * w ^ n) ≠ 0 := by
    intro w
    simp [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn, ivm1]
    tauto
  have ht := (hD t).1 hF.self_of_nhds
  have hn0 : n ≠ 0 := by
    intro h
    apply hne
    rw [hn, h]
    norm_num
  have ht0 : t ≠ 0 := by
    intro h
    have hp := ht.2.2.1
    rw [h, zero_zpow n hn0, mul_zero] at hp
    exact lt_irrefl 0 hp
  have hlin : ContinuousAt (fun u : ℝ => env "c" * u) (t ^ n) := by fun_prop
  have hlog : ContinuousAt (fun u : ℝ => Real.log (env "c" * u)) (t ^ n) :=
    (Real.continuousAt_log ht.2.2.1.ne').comp hlin
  have hnear : ∀ᶠ u : ℝ in 𝓝 (t ^ n),
      0 < env "c" * u ∧ Real.log (env "c" * u) ≠ 0 := by
    filter_upwards [hlin.tendsto.eventually (isOpen_Ioi.mem_nhds ht.2.2.1),
      hlog.tendsto.eventually (eventually_ne_nhds ht.2.2.2)] with u hu hv
    exact ⟨hu, hv⟩
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards [hF] with w hw
      intro g hg
      simp only [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      have hw' := (hD w).1 hw
      simpa [Defined, eval, FieldInterpretation.real, hkn] using hw'.2.1
    · simpa [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate, substitutedValueAt, List.lookup, Defined, eval, FieldInterpretation.real, hkn, ivm1]
        using hnear
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithSubstitutedIntegralValues, ivm1, hne]
    · simp only [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1") (Real.log (env "c" * t ^ n))⁻¹ (t ^ n) := by
        simpa [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate, substitutedValueAt, List.lookup, eval, FieldInterpretation.real, hkn, ivm1] using hΦ
      have hG : HasDerivAt (fun w : ℝ => w ^ n) ((n : ℝ) * t ^ (n - 1)) t :=
        hasDerivAt_zpow n t (Or.inl ht0)
      have h := (hΦ'.comp t hG).const_mul (env "n")⁻¹
      have hfun : (fun w => eval FieldInterpretation.real
          (assignmentWithSubstitutedIntegralValues FieldInterpretation.real env (rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.integrals.map (·.1))
            rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.substs Φ "x" w) rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.result) =
          fun w => (env "n")⁻¹ * Φ "I1" (w ^ n) := by
        funext w
        simp [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate, assignmentWithSubstitutedIntegralValues, substitutedValueAt, List.lookup, eval, FieldInterpretation.real, hkn, ivm1]
      rw [hfun]
      apply h.congr_deriv
      simp [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate, eval, FieldInterpretation.real, hkm, hkn, ivm1]
      rw [hn] at hne ⊢
      rw [hmn]
      field_simp [hne]

theorem rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate_holds_complex_integer_exponents : rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.Holds .complex := by
  show SubstitutionHolds FieldInterpretation.complex "x" rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.conditions
    rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.body rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.result rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.integrals
    rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.substs
  intro env hc t hF
  have hne : env "n" ≠ 0 := by
    have h := hc (.ne (.var "n") (.int 0)) (by simp [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have heq : env "m" = env "n" - 1 := by
    have h := hc (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))
      (by simp [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval, sub_eq_add_neg] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  rcases hkn : intValue? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkn] at h
  have hm : env "m" = (m : ℂ) := (intValue?_eq_some_iff _ _).1 hkm
  have hn : env "n" = (n : ℂ) := (intValue?_eq_some_iff _ _).1 hkn
  have hmn : m = n - 1 := by
    have h : (m : ℂ) = (n : ℂ) - 1 := by simpa [hm, hn] using heq
    exact_mod_cast h
  have ivm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.body ↔
      (m < 0 → w ≠ 0) ∧ (n < 0 → w ≠ 0) ∧ env "c" * w ^ n ≠ 0 ∧
        Complex.log (env "c" * w ^ n) ≠ 0 := by
    intro w
    simp [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkn, ivm1]
    tauto
  have ht := (hD t).1 hF.self_of_nhds
  have hn0 : n ≠ 0 := by
    intro h
    apply hne
    rw [hn, h]
    norm_num
  have ht0 : t ≠ 0 := by
    intro h
    apply ht.2.2.1
    rw [h, zero_zpow n hn0, mul_zero]
  have hpoint1 : env "c" * t ^ n ≠ 1 := by
    intro h
    apply ht.2.2.2
    rw [h, Complex.log_one]
  have hlin : ContinuousAt (fun u : ℂ => env "c" * u) (t ^ n) := by fun_prop
  have hnear : ∀ᶠ u : ℂ in 𝓝 (t ^ n),
      env "c" * u ≠ 0 ∧ Complex.log (env "c" * u) ≠ 0 := by
    filter_upwards [hlin.tendsto.eventually (eventually_ne_nhds ht.2.2.1),
      hlin.tendsto.eventually (eventually_ne_nhds hpoint1)] with u hu0 hu1
    refine ⟨hu0, ?_⟩
    intro hlog
    apply hu1
    have h := Complex.exp_log hu0
    rw [hlog, Complex.exp_zero] at h
    exact h.symm
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards [hF] with w hw
      intro g hg
      simp only [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      have hw' := (hD w).1 hw
      simpa [Defined, eval, FieldInterpretation.complex, hkn] using hw'.2.1
    · simpa [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate, substitutedValueAt, List.lookup, Defined, eval, FieldInterpretation.complex, hkn, ivm1]
        using hnear
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate, Defined, eval, FieldInterpretation.complex, assignmentWithSubstitutedIntegralValues, ivm1, hne]
    · simp only [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1") (Complex.log (env "c" * t ^ n))⁻¹ (t ^ n) := by
        simpa [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate, substitutedValueAt, List.lookup, eval, FieldInterpretation.complex, hkn, ivm1] using hΦ
      have hG : HasDerivAt (fun w : ℂ => w ^ n) ((n : ℂ) * t ^ (n - 1)) t :=
        hasDerivAt_zpow n t (Or.inl ht0)
      have h := (hΦ'.comp t hG).const_mul (env "n")⁻¹
      have hfun : (fun w => eval FieldInterpretation.complex
          (assignmentWithSubstitutedIntegralValues FieldInterpretation.complex env (rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.integrals.map (·.1))
            rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.substs Φ "x" w) rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.result) =
          fun w => (env "n")⁻¹ * Φ "I1" (w ^ n) := by
        funext w
        simp [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate, assignmentWithSubstitutedIntegralValues, substitutedValueAt, List.lookup, eval, FieldInterpretation.complex, hkn, ivm1]
      rw [hfun]
      apply h.congr_deriv
      simp [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate, eval, FieldInterpretation.complex, hkm, hkn, ivm1]
      rw [hn] at hne ⊢
      rw [hmn]
      field_simp [hne]

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 3.1.2 #7: rewriting as another integral. -/
theorem rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.conditions
      rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.body rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.result
      rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.integrals rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "c" = c, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨he1, hn1⟩ := hcs
  subst he1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (P.pow t n), I.lnDefined (c * x) :=
    ((hasDerivAt_id' (P.pow t n)).const_mul _).continuousAt.eventually
      (lc.nhds _ hbc.self_of_nhds)
  have hu2 : ∀ᶠ x in 𝓝 (P.pow t n), ¬I.ln (c * x) = 0 ∨ P.powDefined (I.ln (c * x)) (-1) :=
    Filter.Eventually.mono ((hasDerivAt_fun_comp (f := fun x => c * x) (lc.ln _ hbc.self_of_nhds)
      ((hasDerivAt_id' (P.pow t n)).const_mul _)).continuousAt.eventually_ne hbd0) fun _ hw =>
      Or.inl hw
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => P.pow v n) h1 (K.hasDerivAt_comp_div (f := fun v => v)
    hbb.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  have hp1 : P.pow t (n + (-1)) = P.pow t n / t ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1]
  clear hu1 hu2 hba hbb hbc hbd h1 hp1
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t (n + (-1)) = W1 at *
  generalize P.pow t n = W2 at *
  field_simp

theorem rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate_holds_real : rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitution_holds_complex_integer_exponents : rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate) rfl []
    (by simp [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitution, rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate]) (by simp)
    rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitution_holds_real : rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitution.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate) rfl []
    (by simp [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitution, rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate]) (by simp)
    rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitution_holds_real_integer_exponents : rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate) rfl []
    (by simp [rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitution, rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate]) (by simp)
    rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate_holds_real_integer_exponents
