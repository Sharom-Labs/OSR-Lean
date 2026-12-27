module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter07.Section07_02_04.StatedRules001To055
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.ComplexArccosh
import OSR.FractionalPower.Functions
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_real_integer_exponents : rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting.conditions rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting.body rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting.result rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting, Defined, eval, FieldInterpretation.real, hk_p] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting, Defined, eval, FieldInterpretation.real, hk_p, hk_n] at h
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting, Defined, eval, FieldInterpretation.real, hk_p, hk_n, hk_m] at h
  have heq : env "d2" * env "e1" + env "d1" * env "e2" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "d2") (.var "e1")) (.app2 .mul (.var "d1") (.var "e2"))) (.int 0)) (by simp [rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting])
    simpa [Condition.Holds, Defined, eval] using h
  have hprod : ∀ w : ℝ, (env "d1" + env "e1" * w) * (env "d2" + env "e2" * w) = env "d1" * env "d2" + env "e1" * env "e2" * w ^ 2 := by
    intro w; linear_combination w * heq
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting, Defined, eval, FieldInterpretation.real, i2, hk_p, hk_n, hk_m] at hw ⊢
    have hp := hprod w
    have key : ∀ k : ℤ, (k < 0 → ¬env "d1" + env "e1" * w = 0) → (k < 0 → ¬env "d2" + env "e2" * w = 0) →
        (k < 0 → ¬env "d1" * env "d2" + env "e1" * env "e2" * w ^ 2 = 0) := by
      intro k h1 h2 hk h0; rw [← hp] at h0
      rcases mul_eq_zero.1 h0 with h | h
      · exact h1 hk h
      · exact h2 hk h
    have := key kp
    tauto
  · exact Eventually.of_forall fun w => by simp [rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting.integrals.map (·.1)) Φ "x" w) rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting.result) = Φ "I1" := by
      funext w; simp [rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    simp [rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting, eval, FieldInterpretation.real, i2, hk_p, hk_n, hk_m]
    first
      | exact Or.inl trivial
      | (left; rw [mul_assoc ((env "f" * t) ^ km), ← mul_zpow, hprod t])
      | (left; rw [← mul_zpow, hprod t])
      | (left; congr 1; linear_combination (-t) * heq)
      | (left; congr 1; linear_combination t * heq)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 7.2.4 #1: rewriting as another integral. -/
theorem rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (chc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting.conditions
      rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting.body rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting.result
      rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting.integrals := by
  intro env hcs t hF
  simp [rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "d2" = d2, env "e1" = e1,
    env "e2" = e2, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, hi1⟩ := hcs
  have hbdn := chc.eventually_sqrt_factors_defined_ne_zero ic hbd
  have hbdr5 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hbdn.1.mono fun _ h => h.1
  have hbds5 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hbdn.2.mono fun _ h => Or.inl h.1
  have hbdr7 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hbdn.1.mono fun _ h => h.2
  have hbds7 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hbdn.2.mono fun _ h => Or.inl h.2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbdr52 := ic.root_sq _ hbdr5.self_of_nhds
  have hbds5u0 := ic.radicand_ne_zero_of_root_ne_zero hbdr5.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbds5.self_of_nhds)
  have hbds50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbds5.self_of_nhds
  have hbdr72 := ic.root_sq _ hbdr7.self_of_nhds
  have hbds7u0 := ic.radicand_ne_zero_of_root_ne_zero hbdr7.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbds7.self_of_nhds)
  have hbds70 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbds7.self_of_nhds
  have hqe (x : 𝕜) : d1 * d2 + e1 * e2 * x ^ 2 = (d1 + e1 * x) * (d2 + e2 * x) := by
    linear_combination -x * he1
  obtain ⟨k, hk⟩ : ∃ k : ℤ, p = k := hi1.imp fun k hk => (I.toInt?_eq _ _).1 hk
  have hqd : ∀ᶠ x in 𝓝 t, P.powDefined (d1 * d2 + e1 * e2 * x ^ 2) p :=
    (hbb.and hbc).mono fun x ⟨h1, h2⟩ => by
      rw [hqe]
      exact K.defined_of_toInt?_of_ne_zero (mul_ne_zero (K.ne_zero _ _ h1) (K.ne_zero _ _ h2)) hi1
  have hqp : P.pow (d1 * d2 + e1 * e2 * t ^ 2) p = P.pow (d1 + e1 * t) p * P.pow (d2 + e2 * t) p :=
    by
    rw [hqe, hk, K.pow_int, K.pow_int, K.pow_int, mul_zpow]
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd
  rw [hqp]
  ring

theorem rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_real : rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting.HoldsForAllExponents .real :=
  rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real ArccoshDerivativeLaws.real

theorem rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_complex : rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    ArccoshDerivativeLaws.complex

end

end OSR.Rubi
