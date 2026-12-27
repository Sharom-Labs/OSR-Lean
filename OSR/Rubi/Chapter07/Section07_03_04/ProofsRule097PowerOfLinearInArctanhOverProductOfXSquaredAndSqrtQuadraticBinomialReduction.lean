module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules097To107WithPowersOfXAndQuadraticBinomial
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.HyperbolicDerivatives
import OSR.Toolkit.IntegerPowers

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReduction_holds_real_integer_exponents : rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReduction.conditions rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReduction.body rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReduction.result rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReduction.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have he : env "e" = -(env "c" ^ 2 * env "d") := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReduction])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, i2] at h
    linear_combination h
  rcases hk : intValue? (env "p") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReduction, Defined, eval, FieldInterpretation.real, hk, i2, im1] at h
  have h_p : env "p" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hk
  have hk0 : 0 < k := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReduction])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, h_p] at h
    exact_mod_cast h
  have ep : intValue? (env "p" + -1 * 1) = some (k - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_p]; push_cast; ring)
  have ep' : intValue? (env "p" + -1) = some (k - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_p]; push_cast; ring)
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReduction.body →
      -1 < env "c" * w ∧ env "c" * w < 1 ∧ 0 < (env "d" + env "e" * w ^ 2) ∧ w ≠ 0 := by
    intro w h
    simp [rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReduction, Defined, eval, FieldInterpretation.real, hk, i2, im1, show ¬ k < 0 by omega] at h
    exact ⟨h.1.1, h.1.2, lt_of_le_of_ne h.2.1 (fun h0 => h.2.2.2 (by rw [← h0, Real.sqrt_zero])), h.2.2.1⟩
  obtain ⟨hd1, hd2, hQ, ht0⟩ := hBody t hF.self_of_nhds
  have hd0 : env "d" ≠ 0 := by
    intro h0; rw [he, h0] at hQ; simp at hQ
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hb := hBody w hw
    have hs := Real.sqrt_ne_zero'.2 (hb.2.2.1)
    have hle := (hb.2.2.1).le
    simp [Defined, eval, FieldInterpretation.real, hk, i2, im1, ep, ep', show ¬ k - 1 < 0 by omega]
    first | done | tauto
  · filter_upwards [hF] with w hw
    have hb := hBody w hw
    have hle := (hb.2.2.1).le
    simp [rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, hk, i2, im1, show ¬ k < 0 by omega, hd0]
    first | done | tauto
  · simp only [rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "b" * Real.artanh (env "c" * t)) ^ (k - 1) * (t * Real.sqrt (env "d" + env "e" * t ^ 2))⁻¹) t := by
      convert hΦ using 1; simp [eval, FieldInterpretation.real, hk, i2, im1, ep, ep']
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReduction.integrals.map (·.1)) Φ "x" w) rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReduction.result) =
        fun w => -1 * Real.sqrt (env "d" + env "e" * w ^ 2) * (env "a" + env "b" * Real.artanh (env "c" * w)) ^ k * (env "d" * w)⁻¹ + env "b" * env "c" * env "p" * Φ "I1" w := by
      funext w; simp [rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, hk, i2, im1]
      try ring1
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReduction.body = (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k * (t ^ 2 * Real.sqrt (env "d" + env "e" * t ^ 2))⁻¹ := by
      simp [rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReduction, eval, FieldInterpretation.real, hk, i2, im1]
    rw [hfun, hEF]
    have hQd : HasDerivAt (fun w => (env "d" + env "e" * w ^ 2)) (env "e" * (2 * t)) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d")
    have hq := hQd.sqrt hQ.ne'
    have hcx : HasDerivAt (fun w => env "c" * w) (env "c") t := by
      simpa using (hasDerivAt_id t).const_mul (env "c")
    have hM := (((Toolkit.hasDerivAt_artanh_of_mem hd1 hd2).comp t hcx).const_mul (env "b")).const_add (env "a")
    have hMk := (hasDerivAt_zpow k _ (Or.inr hk0.le)).comp t hM
    have hdx := ((hasDerivAt_id t).const_mul (env "d")).inv (mul_ne_zero hd0 ht0)
    refine ((((hq.const_mul (-1)).mul hMk).mul hdx).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, Pi.inv_apply, id, mul_one]
    have hD1 : (1 - (env "c" * t) ^ 2) ≠ 0 := (by nlinarith)
    have hD1' : (1 - env "c" ^ 2 * t ^ 2) ≠ 0 := by rw [show (1 - env "c" ^ 2 * t ^ 2) = (1 - (env "c" * t) ^ 2) by ring]; exact hD1
    rw [show (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k = (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (k - 1) * (env "a" + env "b" * Real.artanh (env "c" * t)) by
      rw [← Toolkit.real_zpow_succ_of_nonneg _ _ (by omega)]; congr 1; ring, h_p]
    have hq2 : Real.sqrt (env "d" + env "e" * t ^ 2) ^ 2 = (env "d" + env "e" * t ^ 2) := Real.sq_sqrt hQ.le
    have hq0 : Real.sqrt (env "d" + env "e" * t ^ 2) ≠ 0 := Real.sqrt_ne_zero'.2 hQ
    generalize Real.artanh (env "c" * t) = AT
    generalize (env "a" + env "b" * AT) ^ (k - 1) = Mk
    rw [he] at hq2 ⊢
    generalize Real.sqrt (env "d" + (-(env "c" ^ 2 * env "d")) * t ^ 2) = q at hq2 hq0 ⊢
    have hd : env "d" = q ^ 2 / (1 - (env "c" * t) ^ 2) := by
      rw [eq_div_iff hD1]; linear_combination -hq2
    rw [hd]
    field_simp
    ring

theorem rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReductionCopyFrom07_03_01_holds_real_integer_exponents : rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReductionCopyFrom07_03_01.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReductionCopyFrom07_03_01.conditions rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReductionCopyFrom07_03_01.body rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReductionCopyFrom07_03_01.result rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReductionCopyFrom07_03_01.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have he : env "e" = -(env "c" ^ 2 * env "d") := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReductionCopyFrom07_03_01])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, i2] at h
    linear_combination h
  rcases hk : intValue? (env "p") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReductionCopyFrom07_03_01, Defined, eval, FieldInterpretation.real, hk, i2, im1] at h
  have h_p : env "p" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hk
  have hk0 : 0 < k := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReductionCopyFrom07_03_01])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, h_p] at h
    exact_mod_cast h
  have ep : intValue? (env "p" + -1 * 1) = some (k - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_p]; push_cast; ring)
  have ep' : intValue? (env "p" + -1) = some (k - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_p]; push_cast; ring)
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReductionCopyFrom07_03_01.body →
      -1 < env "c" * w ∧ env "c" * w < 1 ∧ 0 < (env "d" + env "e" * w ^ 2) ∧ w ≠ 0 := by
    intro w h
    simp [rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReductionCopyFrom07_03_01, Defined, eval, FieldInterpretation.real, hk, i2, im1, show ¬ k < 0 by omega] at h
    exact ⟨h.1.1, h.1.2, lt_of_le_of_ne h.2.1 (fun h0 => h.2.2.2 (by rw [← h0, Real.sqrt_zero])), h.2.2.1⟩
  obtain ⟨hd1, hd2, hQ, ht0⟩ := hBody t hF.self_of_nhds
  have hd0 : env "d" ≠ 0 := by
    intro h0; rw [he, h0] at hQ; simp at hQ
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReductionCopyFrom07_03_01, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hb := hBody w hw
    have hs := Real.sqrt_ne_zero'.2 (hb.2.2.1)
    have hle := (hb.2.2.1).le
    simp [Defined, eval, FieldInterpretation.real, hk, i2, im1, ep, ep', show ¬ k - 1 < 0 by omega]
    first | done | tauto
  · filter_upwards [hF] with w hw
    have hb := hBody w hw
    have hle := (hb.2.2.1).le
    simp [rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReductionCopyFrom07_03_01, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, hk, i2, im1, show ¬ k < 0 by omega, hd0]
    first | done | tauto
  · simp only [rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReductionCopyFrom07_03_01, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "b" * Real.artanh (env "c" * t)) ^ (k - 1) * (t * Real.sqrt (env "d" + env "e" * t ^ 2))⁻¹) t := by
      convert hΦ using 1; simp [eval, FieldInterpretation.real, hk, i2, im1, ep, ep']
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReductionCopyFrom07_03_01.integrals.map (·.1)) Φ "x" w) rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReductionCopyFrom07_03_01.result) =
        fun w => -1 * Real.sqrt (env "d" + env "e" * w ^ 2) * (env "a" + env "b" * Real.artanh (env "c" * w)) ^ k * (env "d" * w)⁻¹ + env "b" * env "c" * env "p" * Φ "I1" w := by
      funext w; simp [rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReductionCopyFrom07_03_01, eval, assignmentWithIntegralValues, FieldInterpretation.real, hk, i2, im1]
      try ring1
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReductionCopyFrom07_03_01.body = (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k * (t ^ 2 * Real.sqrt (env "d" + env "e" * t ^ 2))⁻¹ := by
      simp [rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReductionCopyFrom07_03_01, eval, FieldInterpretation.real, hk, i2, im1]
    rw [hfun, hEF]
    have hQd : HasDerivAt (fun w => (env "d" + env "e" * w ^ 2)) (env "e" * (2 * t)) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d")
    have hq := hQd.sqrt hQ.ne'
    have hcx : HasDerivAt (fun w => env "c" * w) (env "c") t := by
      simpa using (hasDerivAt_id t).const_mul (env "c")
    have hM := (((Toolkit.hasDerivAt_artanh_of_mem hd1 hd2).comp t hcx).const_mul (env "b")).const_add (env "a")
    have hMk := (hasDerivAt_zpow k _ (Or.inr hk0.le)).comp t hM
    have hdx := ((hasDerivAt_id t).const_mul (env "d")).inv (mul_ne_zero hd0 ht0)
    refine ((((hq.const_mul (-1)).mul hMk).mul hdx).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, Pi.inv_apply, id, mul_one]
    have hD1 : (1 - (env "c" * t) ^ 2) ≠ 0 := (by nlinarith)
    have hD1' : (1 - env "c" ^ 2 * t ^ 2) ≠ 0 := by rw [show (1 - env "c" ^ 2 * t ^ 2) = (1 - (env "c" * t) ^ 2) by ring]; exact hD1
    rw [show (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k = (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (k - 1) * (env "a" + env "b" * Real.artanh (env "c" * t)) by
      rw [← Toolkit.real_zpow_succ_of_nonneg _ _ (by omega)]; congr 1; ring, h_p]
    have hq2 : Real.sqrt (env "d" + env "e" * t ^ 2) ^ 2 = (env "d" + env "e" * t ^ 2) := Real.sq_sqrt hQ.le
    have hq0 : Real.sqrt (env "d" + env "e" * t ^ 2) ≠ 0 := Real.sqrt_ne_zero'.2 hQ
    generalize Real.artanh (env "c" * t) = AT
    generalize (env "a" + env "b" * AT) ^ (k - 1) = Mk
    rw [he] at hq2 ⊢
    generalize Real.sqrt (env "d" + (-(env "c" ^ 2 * env "d")) * t ^ 2) = q at hq2 hq0 ⊢
    have hd : env "d" = q ^ 2 / (1 - (env "c" * t) ^ 2) := by
      rw [eq_div_iff hD1]; linear_combination -hq2
    rw [hd]
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.3.1 #109: lowering `p` by 1. -/
theorem rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReductionCopyFrom07_03_01_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReductionCopyFrom07_03_01.conditions
      rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReductionCopyFrom07_03_01.body rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReductionCopyFrom07_03_01.result
      rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReductionCopyFrom07_03_01.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReductionCopyFrom07_03_01, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, ho1⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hbai : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hba.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc2 := ic.root_sq _ hbc.self_of_nhds
  obtain ⟨hbda0, hbdb0⟩ :=
    hbd.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbai0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbai.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arctanh (c * x)) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬x = 0 ∧ ¬I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = 0 ∨ P.powDefined
    (x * I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbai] with x hba hbb hbc hbd hbai
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := hbd.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbai0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbai
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬d = 0 ∧ ¬x = 0 ∨ P.powDefined (d * x) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbai] with x hba hbb hbc hbd hbai
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := hbd.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbai0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbai
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_fun_comp (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2)
    (ic.root _ hbc.self_of_nhds (by grind)) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arctanh (c * v))
    hbb.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arctanh _ hba.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) (p + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arctanh (c * t)) p / (a + b * I.fn UnaryOperation.arctanh (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hbai hd1 h1 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) p = W2 at *
  generalize I.root (d + (-(c ^ 2 * d)) * t ^ 2) 2 = z1 at *
  generalize I.fn UnaryOperation.arctanh (c * t) = z2 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  have hfa2 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz2 : a + b * z2 = z2 at *
  have hbda_t : t ≠ 0 := by
    rintro rfl
    simp at hbda0
  field_simp
  subst hz2
  grind

theorem rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReductionCopyFrom07_03_01_holds_real : rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReductionCopyFrom07_03_01.HoldsForAllExponents .real :=
  rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReductionCopyFrom07_03_01_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real

theorem rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReductionCopyFrom07_03_01_holds_complex : rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReductionCopyFrom07_03_01.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReductionCopyFrom07_03_01_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex

end

end OSR.Rubi
