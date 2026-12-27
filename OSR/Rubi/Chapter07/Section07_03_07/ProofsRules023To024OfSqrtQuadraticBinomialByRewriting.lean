module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter07.Section07_03_07.StatedRules013To024OfArctanhOrArccothOfQuotientOfXBySqrtQuadraticBinomial
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.Functions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.RootsOfQuadratics

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology

theorem rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_holds_real_integer_exponents : rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.Holds .real := by
  change ReductionHolds FieldInterpretation.real "x" rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.conditions rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.body rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.result rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.integrals
  intro env guards t source
  have dep := guards _ (show rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.conditions[1]! ∈ rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.conditions by simp [rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting])
  norm_num [rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting,Condition.Holds,Defined,eval,FieldInterpretation.real] at dep
  have atPt := source.self_of_nhds
  rcases hm : intValue? (env "m") with _ | m
  · simp [rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting,Defined,eval,FieldInterpretation.real,hm] at atPt
  norm_num [rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting,Defined,eval,FieldInterpretation.real,hm] at atPt
  have pos : 0 < env "a"+env "b"*t^2 := by
    by_contra! h
    grind [Real.sqrt_eq_zero_of_nonpos]
  have pos₂ : 0 < env "d"+env "e"*t^2 := by
    by_contra! h
    grind [Real.sqrt_eq_zero_of_nonpos]
  have coef := Toolkit.hasDerivAt_sqrt_ratio_zero_of_proportional (env "a") (env "b") (env "d") (env "e") t (by linarith) pos pos₂
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j
    filter_upwards [source] with z h
    norm_num [rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting,Defined,eval,assignmentWithIntegralValues,FieldInterpretation.real,hm] at h ⊢
    tauto
  · filter_upwards [source] with z h
    norm_num [rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting,Defined,eval,assignmentWithIntegralValues,FieldInterpretation.real,hm] at h ⊢
    tauto
  · have s := slopes (rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.integrals[0]!) (by simp [rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting])
    norm_num [rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting,Defined,eval,assignmentWithIntegralValues,FieldInterpretation.real,hm] at s ⊢
    apply (coef.mul s).congr_deriv
    have rootnz := (Real.sqrt_pos.mpr pos).ne'
    field_simp [rootnz]
    all_goals ring

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCopyFrom07_03_04_holds_real_integer_exponents : rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCopyFrom07_03_04.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCopyFrom07_03_04.conditions rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCopyFrom07_03_04.body rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCopyFrom07_03_04.result rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCopyFrom07_03_04.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCopyFrom07_03_04, Defined, eval, FieldInterpretation.real, hk_m] at h
  have hbd : env "b" * env "d" = env "a" * env "e" := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e"))) (.int 0)) (by simp [rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCopyFrom07_03_04])
    simp [Condition.Holds, Defined, eval] at h; linear_combination h
  have hpt : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCopyFrom07_03_04.body →
      0 < env "a" + env "b" * w ^ 2 ∧ 0 < env "d" + env "e" * w ^ 2 := by
    intro w hw
    simp [rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCopyFrom07_03_04, Defined, eval, FieldInterpretation.real, i2, im1, hk_m] at hw
    have k1 : Real.sqrt (env "a" + env "b" * w ^ 2) ≠ 0 := by tauto
    have k2 : Real.sqrt (env "d" + env "e" * w ^ 2) ≠ 0 := by tauto
    exact ⟨Real.sqrt_pos.1 (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm k1)),
      Real.sqrt_pos.1 (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm k2))⟩
  have hK : ∀ w, 0 < env "a" + env "b" * w ^ 2 → 0 < env "d" + env "e" * w ^ 2 → 0 < env "a" + env "b" * t ^ 2 → 0 < env "d" + env "e" * t ^ 2 →
      Real.sqrt (env "a" + env "b" * w ^ 2) * (Real.sqrt (env "d" + env "e" * w ^ 2))⁻¹ = Real.sqrt (env "a" + env "b" * t ^ 2) * (Real.sqrt (env "d" + env "e" * t ^ 2))⁻¹ := by
    intro w h1 h2 h3 h4
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, ← Real.sqrt_div' _ h2.le, ← Real.sqrt_div' _ h4.le]
    congr 1
    rw [div_eq_div_iff h2.ne' h4.ne']
    linear_combination (w ^ 2 - t ^ 2) * hbd
  obtain ⟨hA0, hD0⟩ := hpt t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCopyFrom07_03_04, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCopyFrom07_03_04, Defined, eval, FieldInterpretation.real, i2, im1, hk_m] at hw ⊢
    tauto
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2⟩ := hpt w hw
    simp [rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCopyFrom07_03_04, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_m]
    exact ⟨h1.le, h2.le, (Real.sqrt_pos.2 h2).ne'⟩
  · simp only [rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCopyFrom07_03_04, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hev : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCopyFrom07_03_04.integrals.map (·.1)) Φ "x" w) rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCopyFrom07_03_04.result) =ᶠ[𝓝 t]
        fun w => Real.sqrt (env "a" + env "b" * t ^ 2) * (Real.sqrt (env "d" + env "e" * t ^ 2))⁻¹ * Φ "I1" w := by
      filter_upwards [hF] with w hw
      obtain ⟨h1, h2⟩ := hpt w hw
      simp [rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCopyFrom07_03_04, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
      first | exact Or.inl rfl | (left; exact hK w h1 h2 hA0 hD0) | (rw [hK w h1 h2 hA0 hD0])
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    refine (hΦ.const_mul _).congr_deriv ?_
    simp [rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCopyFrom07_03_04, eval, FieldInterpretation.real, i2, im1, hk_m]
    have hsA : Real.sqrt (env "a" + env "b" * t ^ 2) ≠ 0 := (Real.sqrt_pos.2 hA0).ne'
    have hsD : Real.sqrt (env "d" + env "e" * t ^ 2) ≠ 0 := (Real.sqrt_pos.2 hD0).ne'
    (field_simp)

theorem rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_holds_real_integer_exponents : rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.conditions rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.body rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.result rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting, Defined, eval, FieldInterpretation.real, hk_m] at h
  have hbd : env "b" * env "d" = env "a" * env "e" := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e"))) (.int 0)) (by simp [rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting])
    simp [Condition.Holds, Defined, eval] at h; linear_combination h
  have hpt : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.body →
      0 < env "a" + env "b" * w ^ 2 ∧ 0 < env "d" + env "e" * w ^ 2 := by
    intro w hw
    simp [rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting, Defined, eval, FieldInterpretation.real, i2, im1, hk_m] at hw
    have k1 : Real.sqrt (env "a" + env "b" * w ^ 2) ≠ 0 := by tauto
    have k2 : Real.sqrt (env "d" + env "e" * w ^ 2) ≠ 0 := by tauto
    exact ⟨Real.sqrt_pos.1 (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm k1)),
      Real.sqrt_pos.1 (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm k2))⟩
  have hK : ∀ w, 0 < env "a" + env "b" * w ^ 2 → 0 < env "d" + env "e" * w ^ 2 → 0 < env "a" + env "b" * t ^ 2 → 0 < env "d" + env "e" * t ^ 2 →
      Real.sqrt (env "a" + env "b" * w ^ 2) * (Real.sqrt (env "d" + env "e" * w ^ 2))⁻¹ = Real.sqrt (env "a" + env "b" * t ^ 2) * (Real.sqrt (env "d" + env "e" * t ^ 2))⁻¹ := by
    intro w h1 h2 h3 h4
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, ← Real.sqrt_div' _ h2.le, ← Real.sqrt_div' _ h4.le]
    congr 1
    rw [div_eq_div_iff h2.ne' h4.ne']
    linear_combination (w ^ 2 - t ^ 2) * hbd
  obtain ⟨hA0, hD0⟩ := hpt t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting, Defined, eval, FieldInterpretation.real, i2, im1, hk_m] at hw ⊢
    tauto
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2⟩ := hpt w hw
    simp [rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_m]
    exact ⟨h1.le, h2.le, (Real.sqrt_pos.2 h2).ne'⟩
  · simp only [rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hev : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.integrals.map (·.1)) Φ "x" w) rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.result) =ᶠ[𝓝 t]
        fun w => Real.sqrt (env "a" + env "b" * t ^ 2) * (Real.sqrt (env "d" + env "e" * t ^ 2))⁻¹ * Φ "I1" w := by
      filter_upwards [hF] with w hw
      obtain ⟨h1, h2⟩ := hpt w hw
      simp [rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
      first | exact Or.inl rfl | (left; exact hK w h1 h2 hA0 hD0) | (rw [hK w h1 h2 hA0 hD0])
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    refine (hΦ.const_mul _).congr_deriv ?_
    simp [rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting, eval, FieldInterpretation.real, i2, im1, hk_m]
    have hsA : Real.sqrt (env "a" + env "b" * t ^ 2) ≠ 0 := (Real.sqrt_pos.2 hA0).ne'
    have hsD : Real.sqrt (env "d" + env "e" * t ^ 2) ≠ 0 := (Real.sqrt_pos.2 hD0).ne'
    (field_simp)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.3.7 #23: rewriting as another integral. -/
theorem rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.conditions
      rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.body rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.result
      rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.integrals := by
  intro env hcs t hF
  simp [rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩, hbe, hbf⟩ := hF
  obtain ⟨he1, he2⟩ := hcs
  subst he1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x * (I.root (a + c ^ 2 * x ^ 2) 2)⁻¹) ^ 2) = 0 ∨
    P.powDefined (1 + (-(c * x * (I.root (a + c ^ 2 * x ^ 2) 2)⁻¹) ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba2 := ic.root_sq _ hba.self_of_nhds
  have hbbu0 := ic.radicand_ne_zero_of_root_ne_zero hba.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds)
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe2 := ic.root_sq _ hbe.self_of_nhds
  have hbfu0 := ic.radicand_ne_zero_of_root_ne_zero hbe.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf.self_of_nhds)
  have hbf0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((hasDerivAt_fun_comp (f := fun v => a + c ^ 2 * v ^ 2) (ic.root _ hba.self_of_nhds hbbu0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    ((hasDerivAt_fun_comp (f := fun v => d + e * v ^ 2) (ic.root _ hbe.self_of_nhds hbfu0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_inv hbf0)).fun_mul
    h1).congr_deriv ?_
  clear hba hbb hbc hbd hbe hbf hbci h1
  generalize P.pow (I.fn UnaryOperation.arctanh (c * t * (I.root (a + c ^ 2 * t ^ 2) 2)⁻¹)) m = W1 at *
  generalize I.fn UnaryOperation.arctanh (c * t * (I.root (a + c ^ 2 * t ^ 2) 2)⁻¹) = z1 at *
  generalize I.root (a + c ^ 2 * t ^ 2) 2 = z2 at *
  generalize I.root (d + e * t ^ 2) 2 = z3 at *
  have hfa1 : 1 + (-(c * t * z2⁻¹) ^ 2) = 1 + (-((c * t) ^ 2 * z2⁻¹ ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-((c * t) ^ 2 * z2⁻¹ ^ 2)) = zW at *
  field_simp
  grind

theorem rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_holds_real : rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.HoldsForAllExponents .real :=
  rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_holds_complex : rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

/-- 7.3.7 #24: rewriting as another integral. -/
theorem rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.conditions
      rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.body rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.result
      rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.integrals := by
  intro env hcs t hF
  simp [rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩, hbe⟩, hbf, hbg⟩ := hF
  obtain ⟨he1, he2⟩ := hcs
  subst he1
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x * (I.root (a + c ^ 2 * x ^ 2) 2)⁻¹)⁻¹ ^ 2) = 0 ∨
    P.powDefined (1 + (-(c * x * (I.root (a + c ^ 2 * x ^ 2) 2)⁻¹)⁻¹ ^ 2)) (-1) :=
    hbd.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba2 := ic.root_sq _ hba.self_of_nhds
  have hbbu0 := ic.radicand_ne_zero_of_root_ne_zero hba.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds)
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  obtain ⟨⟨hbca0, hbcb0⟩, hbcc0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf2 := ic.root_sq _ hbf.self_of_nhds
  have hbgu0 := ic.radicand_ne_zero_of_root_ne_zero hbf.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbg.self_of_nhds)
  have hbg0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbg.self_of_nhds
  have hbdi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbdi.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((hasDerivAt_fun_comp (f := fun v => a + c ^ 2 * v ^ 2) (ic.root _ hba.self_of_nhds hbbu0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    ((hasDerivAt_fun_comp (f := fun v => d + e * v ^ 2) (ic.root _ hbf.self_of_nhds hbgu0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_inv hbg0)).fun_mul
    h1).congr_deriv ?_
  clear hba hbb hbc hbd hbe hbf hbg hbdi h1
  generalize P.pow (I.fn UnaryOperation.arctanh ((c * t * (I.root (a + c ^ 2 * t ^ 2) 2)⁻¹)⁻¹)) m = W1 at *
  generalize I.fn UnaryOperation.arctanh ((c * t * (I.root (a + c ^ 2 * t ^ 2) 2)⁻¹)⁻¹) = z1 at *
  generalize I.root (a + c ^ 2 * t ^ 2) 2 = z2 at *
  generalize I.root (d + e * t ^ 2) 2 = z3 at *
  have hbcc_z2 : z2 ≠ 0 := by
    rintro rfl
    simp at hbcc0
  generalize hz11 : 1 + (-(c * t * z2⁻¹)⁻¹ ^ 2) = z11 at *
  field_simp
  subst hz11
  grind

theorem rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_holds_real : rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.HoldsForAllExponents .real :=
  rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_holds_complex : rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

end

end OSR.Rubi
