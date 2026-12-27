module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_07.StatedRules001To012OfArctanhOrArccothOfBinomialPowerOrLinearInExp
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.InverseHyperbolicTangent

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

theorem rubi07_03_07Rule004ArccothOfBinomialOverXExpansion_holds_real_integer_exponents : rubi07_03_07Rule004ArccothOfBinomialOverXExpansion.Holds .real := by
  change ReductionHolds FieldInterpretation.real "x" rubi07_03_07Rule004ArccothOfBinomialOverXExpansion.conditions rubi07_03_07Rule004ArccothOfBinomialOverXExpansion.body rubi07_03_07Rule004ArccothOfBinomialOverXExpansion.result rubi07_03_07Rule004ArccothOfBinomialOverXExpansion.integrals
  intro env _ t source
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi07_03_07Rule004ArccothOfBinomialOverXExpansion,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl <;> filter_upwards [source] with z h
    all_goals norm_num [rubi07_03_07Rule004ArccothOfBinomialOverXExpansion,Defined,eval,FieldInterpretation.real] at h ⊢
    all_goals (repeat' apply And.intro) <;> first | tauto | (have b := h; grind)
  · apply Eventually.of_forall
    intro w
    norm_num [rubi07_03_07Rule004ArccothOfBinomialOverXExpansion,Defined,eval,assignmentWithIntegralValues,FieldInterpretation.real]
  · have s₁ := slopes (rubi07_03_07Rule004ArccothOfBinomialOverXExpansion.integrals[0]!) (by simp [rubi07_03_07Rule004ArccothOfBinomialOverXExpansion])
    have s₂ := slopes (rubi07_03_07Rule004ArccothOfBinomialOverXExpansion.integrals[1]!) (by simp [rubi07_03_07Rule004ArccothOfBinomialOverXExpansion])
    have h := source.self_of_nhds
    norm_num [rubi07_03_07Rule004ArccothOfBinomialOverXExpansion,Defined,eval,assignmentWithIntegralValues,FieldInterpretation.real] at s₁ s₂ h ⊢
    apply ((s₁.const_mul (1/2:ℝ)).add (s₂.const_mul (1/2:ℝ)).neg).congr_deriv
    rw [Toolkit.artanh_eq_half_log_difference _ (by tauto) (by tauto)]
    ring

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion_holds_real_integer_exponents : rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion.conditions rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion.body rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion.result rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion.integrals
  intro env hc t hF
  rcases hk_n : intValue? (env "n") with _ | k_n
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_n] at h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> filter_upwards [hF] with w hw <;>
      simp [rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_n] at hw ⊢ <;>
      repeat' (first | assumption | linarith | (constructor; done) | constructor | tauto)
  · exact Eventually.of_forall fun w => by simp [rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_n]
  · simp only [rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hb := hF.self_of_nhds
    simp [rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_n] at hb
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion.integrals.map (·.1)) Φ "x" w) rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion.result) =
        fun w => eval FieldInterpretation.real env (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) * Φ "I1" w + eval FieldInterpretation.real env (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))) * Φ "I2" w := by
      funext w; simp [rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_n]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion, eval, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_n]
    rw [Toolkit.artanh_eq_half_log_sub_half_log]
    · ring_nf
    all_goals (first | tauto | linarith)

theorem rubi07_03_07Rule003ArctanhOfBinomialOverXExpansionCopyFrom07_03_04_holds_real_integer_exponents : rubi07_03_07Rule003ArctanhOfBinomialOverXExpansionCopyFrom07_03_04.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_07Rule003ArctanhOfBinomialOverXExpansionCopyFrom07_03_04.conditions rubi07_03_07Rule003ArctanhOfBinomialOverXExpansionCopyFrom07_03_04.body rubi07_03_07Rule003ArctanhOfBinomialOverXExpansionCopyFrom07_03_04.result rubi07_03_07Rule003ArctanhOfBinomialOverXExpansionCopyFrom07_03_04.integrals
  intro env hc t hF
  rcases hk_n : intValue? (env "n") with _ | k_n
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_03_07Rule003ArctanhOfBinomialOverXExpansionCopyFrom07_03_04, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_n] at h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_07Rule003ArctanhOfBinomialOverXExpansionCopyFrom07_03_04, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> filter_upwards [hF] with w hw <;>
      simp [rubi07_03_07Rule003ArctanhOfBinomialOverXExpansionCopyFrom07_03_04, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_n] at hw ⊢ <;>
      repeat' (first | assumption | linarith | (constructor; done) | constructor | tauto)
  · exact Eventually.of_forall fun w => by simp [rubi07_03_07Rule003ArctanhOfBinomialOverXExpansionCopyFrom07_03_04, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_n]
  · simp only [rubi07_03_07Rule003ArctanhOfBinomialOverXExpansionCopyFrom07_03_04, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hb := hF.self_of_nhds
    simp [rubi07_03_07Rule003ArctanhOfBinomialOverXExpansionCopyFrom07_03_04, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_n] at hb
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_07Rule003ArctanhOfBinomialOverXExpansionCopyFrom07_03_04.integrals.map (·.1)) Φ "x" w) rubi07_03_07Rule003ArctanhOfBinomialOverXExpansionCopyFrom07_03_04.result) =
        fun w => eval FieldInterpretation.real env (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) * Φ "I1" w + eval FieldInterpretation.real env (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))) * Φ "I2" w := by
      funext w; simp [rubi07_03_07Rule003ArctanhOfBinomialOverXExpansionCopyFrom07_03_04, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_n]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rubi07_03_07Rule003ArctanhOfBinomialOverXExpansionCopyFrom07_03_04, eval, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_n]
    rw [Toolkit.artanh_eq_half_log_sub_half_log]
    · ring_nf
    all_goals (first | tauto | linarith)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.3.7 #3: splitting into two integrals. -/
theorem rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (iv : InverseFunctionValueLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion.conditions
      rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion.body rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion.result
      rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion.integrals := by
  intro env _ t hF
  simp [rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(a + b * P.pow x n) ^ 2) = 0 ∨ P.powDefined
    (1 + (-(a + b * P.pow x n) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hla : ∀ᶠ x in 𝓝 t, I.lnDefined (1 + a + b * P.pow x n) := hbb.mono fun x h => by
    have h := (iv.arctanh_ln _ h).1
    rwa [show 1 + (a + b * P.pow x n) = 1 + a + b * P.pow x n by ring] at h
  have hlb : ∀ᶠ x in 𝓝 t, I.lnDefined (1 + -a + -(b * P.pow x n)) := hbb.mono fun x h => by
    have h := (iv.arctanh_ln _ h).2.1
    rwa [show 1 + -(a + b * P.pow x n) = 1 + -a + -(b * P.pow x n) by ring] at h
  have hlc := (iv.arctanh_ln _ hbb.self_of_nhds).2.2
  have hld : 1 + (a + b * P.pow t n) = 1 + a + b * P.pow t n := by ring
  have hle : 1 + -(a + b * P.pow t n) = 1 + -a + -(b * P.pow t n) := by ring
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  rw [hlc, hld, hle]
  ring

theorem rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion_holds_real : rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion.HoldsForAllExponents .real :=
  rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real InverseFunctionValueLaws.real

theorem rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion_holds_complex : rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    InverseFunctionValueLaws.complex

/-- 7.3.7 #4: splitting into two integrals. -/
theorem rubi07_03_07Rule004ArccothOfBinomialOverXExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (iv : InverseFunctionValueLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_07Rule004ArccothOfBinomialOverXExpansion.conditions
      rubi07_03_07Rule004ArccothOfBinomialOverXExpansion.body rubi07_03_07Rule004ArccothOfBinomialOverXExpansion.result
      rubi07_03_07Rule004ArccothOfBinomialOverXExpansion.integrals := by
  intro env _ t hF
  simp [rubi07_03_07Rule004ArccothOfBinomialOverXExpansion, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(a + b * P.pow x n)⁻¹ ^ 2) = 0 ∨ P.powDefined
    (1 + (-(a + b * P.pow x n)⁻¹ ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hla : ∀ᶠ x in 𝓝 t, I.lnDefined (1 + (a + b * P.pow x n)⁻¹) := hbc.mono fun x h => by
    have h := (iv.arctanh_ln _ h).1
    rwa [show 1 + ((a + b * P.pow x n)⁻¹) = 1 + (a + b * P.pow x n)⁻¹ by ring] at h
  have hlb : ∀ᶠ x in 𝓝 t, I.lnDefined (1 + -(a + b * P.pow x n)⁻¹) := hbc.mono fun x h => by
    have h := (iv.arctanh_ln _ h).2.1
    rwa [show 1 + -((a + b * P.pow x n)⁻¹) = 1 + -(a + b * P.pow x n)⁻¹ by ring] at h
  have hlc := (iv.arctanh_ln _ hbc.self_of_nhds).2.2
  have hld : 1 + ((a + b * P.pow t n)⁻¹) = 1 + (a + b * P.pow t n)⁻¹ := by ring
  have hle : 1 + -((a + b * P.pow t n)⁻¹) = 1 + -(a + b * P.pow t n)⁻¹ := by ring
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  rw [hlc, hld, hle]
  ring

theorem rubi07_03_07Rule004ArccothOfBinomialOverXExpansion_holds_real : rubi07_03_07Rule004ArccothOfBinomialOverXExpansion.HoldsForAllExponents
  .real :=
  rubi07_03_07Rule004ArccothOfBinomialOverXExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real
    InverseFunctionValueLaws.real

theorem rubi07_03_07Rule004ArccothOfBinomialOverXExpansion_holds_complex : rubi07_03_07Rule004ArccothOfBinomialOverXExpansion.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_07Rule004ArccothOfBinomialOverXExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex
    InverseFunctionDerivativeLaws.complex InverseFunctionValueLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- rubi734r5Misc: rewriting as another integral. -/
theorem rubi07_03_07Rule005XPowerTimesArctanhOfBinomialReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_07Rule005XPowerTimesArctanhOfBinomialReduction.conditions
      rubi07_03_07Rule005XPowerTimesArctanhOfBinomialReduction.body rubi07_03_07Rule005XPowerTimesArctanhOfBinomialReduction.result
      rubi07_03_07Rule005XPowerTimesArctanhOfBinomialReduction.integrals := by
  intro env hcs t hF
  simp [rubi07_03_07Rule005XPowerTimesArctanhOfBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨-, -, hn1, hn2⟩ := hcs
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(a + b * P.pow x n) ^ 2) = 0 ∨ P.powDefined
    (1 + (-(a + b * P.pow x n) ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + n) :=
    (hba.and hbb).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (m + n) h h2
      (by push_cast; ring)).1
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) :=
    hbb.mono fun x h => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) h h (by push_cast; ring)).1
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -a ^ 2 + -(2 * a * b * P.pow x (n)) + -(b ^ 2 * P.pow x (2 * n)) =
    0 ∨ P.powDefined (1 + (-a ^ 2) + (-(2 * a * b * P.pow x n)) + (-(b ^ 2 * P.pow x (2 * n))))
    (-1) := by
    filter_upwards [hba, hbb, hbc, hbci] with x hba hbb hbc hbci
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci
    have hbbw := al.ne_zero _ _ hbb
    have := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hbb hbb (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => v) hd3.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (ic.hasDerivAt_arctanh _ hbc.self_of_nhds)
    (((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  have hp2 : P.pow t (m + n) = P.pow t m * P.pow t n := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (m + n) hba.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  have hp3 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hbb.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbci hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize I.fn UnaryOperation.arctanh (a + b * P.pow t n) = z1 at *
  generalize P.pow t (m + 1) = W1 at *
  generalize P.pow t (m + n) = W2 at *
  generalize P.pow t (2 * n) = W3 at *
  generalize P.pow t m = W4 at *
  generalize P.pow t n = W5 at *
  generalize hz4 : 1 + (-(a + b * W5) ^ 2) = z4 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz4
  grind

theorem rubi07_03_07Rule005XPowerTimesArctanhOfBinomialReduction_holds_real : rubi07_03_07Rule005XPowerTimesArctanhOfBinomialReduction.HoldsForAllExponents .real :=
  rubi07_03_07Rule005XPowerTimesArctanhOfBinomialReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi07_03_07Rule005XPowerTimesArctanhOfBinomialReduction_holds_complex : rubi07_03_07Rule005XPowerTimesArctanhOfBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_07Rule005XPowerTimesArctanhOfBinomialReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    PowerAlgebraLaws.complex

end

end OSR.Rubi
