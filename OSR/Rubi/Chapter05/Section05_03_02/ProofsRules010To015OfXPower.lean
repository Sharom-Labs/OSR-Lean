module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_02.StatedRules005To024
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewriting with non-degeneracy conditions (numerically checked) -/
def rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate : CalculusRule where
  id := "integration.rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))) (.pow (.var "c") (.int (-1)))) (.int (-1)))))) (.var "p"))))]
  independent := ["a", "b", "c", "m", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1),
    .int (.var "n"),
    .gt (.int 0) (.var "n"),
    .ne (.var "c") (.int 0)]
  priority := 15625
  description := "RUBI 5.3.2 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p:13" "5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p.m#13"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate_holds_real_integer_exponents : rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate.conditions rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate.body
    rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate.result rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate.integrals
  intro env hc t hF
  have hcz : env "c" ≠ 0 := by
    have h := hc (.ne (.var "c") (.int 0)) (by simp [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hneg : env "n" < 0 := by
    have h := hc (.gt (.int 0) (.var "n")) (by simp [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hpos : 1 < env "p" := by
    have h := hc (.gt (.var "p") (.int 1)) (by simp [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkp, hkm] at h
  rcases hkn : intValue? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkp, hkn, hkm] at h
  have hp : env "p" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hn : env "n" = (n : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have hk1 : 1 < k := by
    have : (1 : ℝ) < k := hp ▸ hpos
    exact_mod_cast this
  have hn0 : n < 0 := by rw [hn] at hneg; exact_mod_cast hneg
  have hk0 : ¬ k < 0 := by omega
  have ivn : intValue? (-env "n") = some (-n) := (intValue?_eq_some_iff _ _).2 (by rw [hn]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate.body → w ≠ 0 := by
    intro w h
    simp [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkp, hkn, hk0, hn0, hkm] at h
    tauto
  have hEq : ∀ w, eval FieldInterpretation.real (Function.update env "x" w) rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate.body =
      eval FieldInterpretation.real (Function.update env "x" w) (rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate.integrals.head!.2) := by
    intro w
    simp [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate, eval, FieldInterpretation.real, hkp, hkn, ivn, Toolkit.intValue_real_neg_one, hkm]
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hw0 := hD w hw
    simp [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkp, hkn, hk0, hn0, hkm] at hw
    simp [Defined, eval, FieldInterpretation.real, hkp, ivn, Toolkit.intValue_real_neg_one, hk0, hw0, hcz, zpow_ne_zero n hw0, hkm]
  · filter_upwards with w
    simp [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate, Defined]
  · simp only [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate.result) = Φ "I1" := by
      funext w
      simp [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate, eval, assignmentWithIntegralValues]
    rw [hfun]
    convert hΦ using 1
    simpa [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate] using hEq t

theorem rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate_holds_complex_integer_exponents : rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate.conditions rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate.body
    rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate.result rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate.integrals
  intro env hc t hF
  have hcz : env "c" ≠ 0 := by
    have h := hc (.ne (.var "c") (.int 0)) (by simp [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hneg : (env "n").re < 0 := by
    have h := hc (.gt (.int 0) (.var "n")) (by simp [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex] at h
    exact h.2
  have hpos : 1 < (env "p").re := by
    have h := hc (.gt (.var "p") (.int 1)) (by simp [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex] at h
    exact h.2
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkp, hkm] at h
  rcases hkn : intValue? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkp, hkn, hkm] at h
  have hp : env "p" = (k : ℂ) := (intValue?_eq_some_iff _ _).1 hkp
  have hn : env "n" = (n : ℂ) := (intValue?_eq_some_iff _ _).1 hkn
  have hk1 : 1 < k := by
    rw [hp] at hpos
    have : (1 : ℝ) < k := by simpa using hpos
    exact_mod_cast this
  have hn0 : n < 0 := by
    rw [hn] at hneg
    have : (n : ℝ) < 0 := by simpa using hneg
    exact_mod_cast this
  have hk0 : ¬ k < 0 := by omega
  have ivn : intValue? (-env "n") = some (-n) := (intValue?_eq_some_iff _ _).2 (by rw [hn]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate.body →
      w ≠ 0 := by
    intro w h
    simp [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkp, hkn, hk0, hn0, hkm] at h
    tauto
  have hEq : ∀ w, eval FieldInterpretation.complex (Function.update env "x" w) rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate.body =
      eval FieldInterpretation.complex (Function.update env "x" w) (rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate.integrals.head!.2) := by
    intro w
    simp [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate, eval, FieldInterpretation.complex, hkp, hkn, ivn, Toolkit.intValue_complex_neg_one, hkm]
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hw0 := hD w hw
    simp [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkp, hkn, hk0, hn0, hkm] at hw
    simp [Defined, eval, FieldInterpretation.complex, hkp, ivn, Toolkit.intValue_complex_neg_one, hk0, hw0, hcz, zpow_ne_zero n hw0, hkm]
    exact hw.2.2
  · filter_upwards with w
    simp [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate, Defined]
  · simp only [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate.result) = Φ "I1" := by
      funext w
      simp [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate, eval, assignmentWithIntegralValues]
    rw [hfun]
    convert hΦ using 1
    simpa [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate] using hEq t

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 5.3.2 #13: rewriting as another integral. -/
theorem rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate.conditions
      rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate.body rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate.result
      rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  have hr1 (x : 𝕜) : P.pow x (-n) = (P.pow x (n))⁻¹ := by
    obtain ⟨k, hk⟩ : ∃ k : ℤ, n = k := hcs.2.2.1.imp fun k hk => (I.toInt?_eq _ _).1 hk
    rw [hk, show -(k : 𝕜) = ((-k : ℤ) : 𝕜) by push_cast; ring, K.pow_int, K.pow_int, zpow_neg]
  simp only [hr1] at hF ⊢
  have hr2 (x : 𝕜) : ((P.pow x (n))⁻¹ * (c)⁻¹)⁻¹ = (c * P.pow x (n)) := by
    rw [mul_inv, inv_inv, inv_inv]; ring
  simp only [hr2] at hF ⊢
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, hl1, hi2, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.1 _ hl1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (c * P.pow x n) ^ 2 = 0 ∨ P.powDefined (1 + (c * P.pow x n) ^ 2)
    (-1) :=
    hbc.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (-n) :=
    hbb.mono fun x h => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (-1) (0) (0) (-n) h h (by push_cast; ring)).1
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬(P.pow x (n))⁻¹ = 0 ∧ ¬(c)⁻¹ = 0 ∨ P.powDefined ((P.pow x n)⁻¹ * c⁻¹)
    (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbci] with x hba hbb hbc hbd hbci
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_zero _ _ hbd
    have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci
    have hbbw := al.ne_zero _ _ hbb
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  rfl

theorem rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate_holds_real : rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real ArctanDerivativeLaws.real PowerAlgebraLaws.real
    StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

end

/-! Rules whose substitution is `y = x ^ n`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution.x rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution.conditions rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution.body rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution.result
      rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution.integrals rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_power K A "n" (by decide) (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 6) rfl)))
    fun env hc hn v hv => .mul_right (.pow_of_power_substitution K A hv (hc _ (List.mem_of_getElem? (i := 2) rfl)) hn)
    (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.pow (.app2 _ (.var rfl) .pow_eq_var_of_power_substitution)
    (.int _) (by decide))))) (.var rfl) (by decide))

theorem rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution .real :=
  rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewriting_holds_complex_integer_exponents : rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate) rfl []
    (by simp [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewriting, rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate]) (by simp)
    rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewriting_holds_real : rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewriting.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate) rfl []
    (by simp [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewriting, rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate]) (by simp)
    rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewriting_holds_real_integer_exponents : rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate) rfl []
    (by simp [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewriting, rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate]) (by simp)
    rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate_holds_real_integer_exponents
