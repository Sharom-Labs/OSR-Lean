module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_08.StatedRules002To026
public import OSR.Toolkit.PolyLog
public import OSR.Toolkit.PowerBase
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCutPolyLog
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 8.8: proofs (core v2 layout, docs/core-v2.md)

Each `…_holdsF` proves a rule in any interpretation with the power laws (`PowerDerivativeLaws`) and the
polylogarithm (`PolyLogDerivativeLaws`, in `OSR.Toolkit.PolyLog`); the statements over ℝ and over ℂ are its
two instances. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {L : 𝕜 → 𝕜 → 𝕜} {D : Set 𝕜}

theorem rubi08_08Rule002PolylogOfXPowerReduction_holds_of_laws (K : PowerDerivativeLaws I P) (lc : PolyLogDerivativeLaws I L D) (A : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi08_08Rule002PolylogOfXPowerReduction.conditions rubi08_08Rule002PolylogOfXPowerReduction.body
      rubi08_08Rule002PolylogOfXPowerReduction.result rubi08_08Rule002PolylogOfXPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_08Rule002PolylogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, lc.head, lc.dom] at hcs hF ⊢
  generalize env "n" = n, env "a" = a, env "b" = b, env "p" = p, env "q" = q at *
  obtain ⟨⟨hp, hq⟩, hD⟩ := hF
  have ht := K.ne_zero _ _ hp.self_of_nhds
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hL := lc.hasDerivAt_pow_pow (s := n + -1) K hp.self_of_nhds hq.self_of_nhds
    hD.self_of_nhds (A.ne_zero _ _ hq.self_of_nhds)
  rw [neg_add_cancel_right] at hL
  have H := ((hasDerivAt_id' t).fun_mul hL).fun_add (hΦ.const_mul (-(p * q)))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; ring)
  field_simp
  ring

theorem rubi08_08Rule002PolylogOfXPowerReduction_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule002PolylogOfXPowerReduction.heads rubi08_08Rule002PolylogOfXPowerReduction .real :=
  ⟨polyLog_allHeadsHaveMeaning_real, fun E hE => rubi08_08Rule002PolylogOfXPowerReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PolyLogDerivativeLaws.real hE)
    (PowerAlgebraLaws.real_with_heads E)⟩

theorem rubi08_08Rule002PolylogOfXPowerReduction_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule002PolylogOfXPowerReduction.heads rubi08_08Rule002PolylogOfXPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨polyLog_allHeadsHaveMeaning_complex, fun E hE => rubi08_08Rule002PolylogOfXPowerReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PolyLogDerivativeLaws.complex hE)
    (PowerAlgebraLaws.complex_with_heads E)⟩

theorem rubi08_08Rule003PolylogOfXPowerReduction_holds_of_laws (K : PowerDerivativeLaws I P) (lc : PolyLogDerivativeLaws I L D) (A : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi08_08Rule003PolylogOfXPowerReduction.conditions rubi08_08Rule003PolylogOfXPowerReduction.body
      rubi08_08Rule003PolylogOfXPowerReduction.result rubi08_08Rule003PolylogOfXPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_08Rule003PolylogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, lc.head, lc.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "n" = n, env "a" = a, env "b" = b, env "p" = p, env "q" = q at *
  obtain ⟨⟨hp, hq⟩, hD⟩ := hF
  have ht := K.ne_zero _ _ hp.self_of_nhds
  obtain ⟨-, -, -, hp0, hq0⟩ := hcs
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hL := lc.hasDerivAt_pow_pow (s := n) K hp.self_of_nhds hq.self_of_nhds
    hD.self_of_nhds (A.ne_zero _ _ hq.self_of_nhds)
  have H := (((hasDerivAt_id' t).fun_mul hL).mul_const (q⁻¹ * p⁻¹)).fun_add
    (hΦ.const_mul (-(q⁻¹ * p⁻¹)))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; ring)
  field_simp
  ring

theorem rubi08_08Rule003PolylogOfXPowerReduction_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule003PolylogOfXPowerReduction.heads rubi08_08Rule003PolylogOfXPowerReduction .real :=
  ⟨polyLog_allHeadsHaveMeaning_real, fun E hE => rubi08_08Rule003PolylogOfXPowerReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PolyLogDerivativeLaws.real hE)
    (PowerAlgebraLaws.real_with_heads E)⟩

theorem rubi08_08Rule003PolylogOfXPowerReduction_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule003PolylogOfXPowerReduction.heads rubi08_08Rule003PolylogOfXPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨polyLog_allHeadsHaveMeaning_complex, fun E hE => rubi08_08Rule003PolylogOfXPowerReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PolyLogDerivativeLaws.complex hE)
    (PowerAlgebraLaws.complex_with_heads E)⟩

theorem rubi08_08Rule005PolylogOfLinearPowerOverLinearClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (lc : PolyLogDerivativeLaws I L D) (A : PowerAlgebraLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi08_08Rule005PolylogOfLinearPowerOverLinearClosedForm.conditions rubi08_08Rule005PolylogOfLinearPowerOverLinearClosedForm.body
      rubi08_08Rule005PolylogOfLinearPowerOverLinearClosedForm.result := by
  intro env hcs t hF
  simp [rubi08_08Rule005PolylogOfLinearPowerOverLinearClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, lc.head, lc.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  obtain ⟨hde, -, -, hp0, he⟩ := hcs
  obtain ⟨⟨hp, hD⟩, hE⟩ := hF
  have hu := K.ne_zero _ _ hp.self_of_nhds
  have hv := K.ne_zero_of_ne_zero_or_powDefined_neg_one hE.self_of_nhds
  refine ⟨by tauto, ?_⟩
  have H := (lc.hasDerivAt_affine_pow (s := n) K hp.self_of_nhds hD.self_of_nhds
    (A.ne_zero _ _ hp.self_of_nhds)).mul_const (p⁻¹ * e⁻¹)
  refine H.congr_deriv ?_
  have hz : b * (d + e * t) = e * (a + b * t) := by linear_combination hde
  generalize L n _ = l at *
  rw [← div_eq_mul_inv l, eq_div_iff hv]
  field_simp
  linear_combination l * hz

theorem rubi08_08Rule005PolylogOfLinearPowerOverLinearClosedForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule005PolylogOfLinearPowerOverLinearClosedForm.heads rubi08_08Rule005PolylogOfLinearPowerOverLinearClosedForm .real :=
  ⟨polyLog_allHeadsHaveMeaning_real, fun E hE => rubi08_08Rule005PolylogOfLinearPowerOverLinearClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PolyLogDerivativeLaws.real hE)
    (PowerAlgebraLaws.real_with_heads E)⟩

theorem rubi08_08Rule005PolylogOfLinearPowerOverLinearClosedForm_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule005PolylogOfLinearPowerOverLinearClosedForm.heads rubi08_08Rule005PolylogOfLinearPowerOverLinearClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨polyLog_allHeadsHaveMeaning_complex, fun E hE => rubi08_08Rule005PolylogOfLinearPowerOverLinearClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PolyLogDerivativeLaws.complex hE)
    (PowerAlgebraLaws.complex_with_heads E)⟩

theorem rubi08_08Rule006PolylogOfXPowerOverXClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (lc : PolyLogDerivativeLaws I L D) (A : PowerAlgebraLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi08_08Rule006PolylogOfXPowerOverXClosedForm.conditions rubi08_08Rule006PolylogOfXPowerOverXClosedForm.body
      rubi08_08Rule006PolylogOfXPowerOverXClosedForm.result := by
  intro env hcs t hF
  simp [rubi08_08Rule006PolylogOfXPowerOverXClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, lc.head, lc.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "n" = n, env "a" = a, env "b" = b, env "p" = p, env "q" = q at *
  obtain ⟨-, -, hp0, hq0⟩ := hcs
  obtain ⟨⟨⟨hp, hq⟩, hD⟩, hx⟩ := hF
  have ht := K.ne_zero _ _ hp.self_of_nhds
  refine ⟨by tauto, ?_⟩
  have H := (lc.hasDerivAt_pow_pow (s := n) K hp.self_of_nhds hq.self_of_nhds
    hD.self_of_nhds (A.ne_zero _ _ hq.self_of_nhds)).mul_const (q⁻¹ * p⁻¹)
  refine H.congr_deriv ?_
  field_simp

theorem rubi08_08Rule006PolylogOfXPowerOverXClosedForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule006PolylogOfXPowerOverXClosedForm.heads rubi08_08Rule006PolylogOfXPowerOverXClosedForm .real :=
  ⟨polyLog_allHeadsHaveMeaning_real, fun E hE => rubi08_08Rule006PolylogOfXPowerOverXClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PolyLogDerivativeLaws.real hE)
    (PowerAlgebraLaws.real_with_heads E)⟩

theorem rubi08_08Rule006PolylogOfXPowerOverXClosedForm_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule006PolylogOfXPowerOverXClosedForm.heads rubi08_08Rule006PolylogOfXPowerOverXClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨polyLog_allHeadsHaveMeaning_complex, fun E hE => rubi08_08Rule006PolylogOfXPowerOverXClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PolyLogDerivativeLaws.complex hE)
    (PowerAlgebraLaws.complex_with_heads E)⟩

theorem rubi08_08Rule007XPowerTimesPolylogOfXPowerReduction_holds_of_laws (K : PowerDerivativeLaws I P) (lc : PolyLogDerivativeLaws I L D) (A : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi08_08Rule007XPowerTimesPolylogOfXPowerReduction.conditions rubi08_08Rule007XPowerTimesPolylogOfXPowerReduction.body
      rubi08_08Rule007XPowerTimesPolylogOfXPowerReduction.result rubi08_08Rule007XPowerTimesPolylogOfXPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_08Rule007XPowerTimesPolylogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, lc.head, lc.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "d" = d, env "m" = m, env "n" = n, env "a" = a, env "b" = b, env "p" = p, env "q" = q at *
  obtain ⟨hm, ⟨hp, hq⟩, hD⟩ := hF
  have hdt := K.ne_zero _ _ hm.self_of_nhds
  have hd := left_ne_zero_of_mul hdt
  have ht := right_ne_zero_of_mul hdt
  have hm' := hm.mono fun _ h => K.defined_add_one h
  have hm1 : m + 1 ≠ 0 := fun h => hcs.1 (by linear_combination h)
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hM := K.hasDerivAt_const_mul_pow_div hm'.self_of_nhds
  have hL := lc.hasDerivAt_pow_pow (s := n + -1) K hp.self_of_nhds hq.self_of_nhds
    hD.self_of_nhds (A.ne_zero _ _ hq.self_of_nhds)
  rw [neg_add_cancel_right] at hL
  have H := ((hM.fun_mul hL).mul_const ((m + 1)⁻¹ * d⁻¹)).fun_add
    (hΦ.const_mul (-(p * q * (m + 1)⁻¹)))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; ring)
  rw [K.pow_add_one m hdt]
  field_simp
  ring

theorem rubi08_08Rule007XPowerTimesPolylogOfXPowerReduction_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule007XPowerTimesPolylogOfXPowerReduction.heads rubi08_08Rule007XPowerTimesPolylogOfXPowerReduction .real :=
  ⟨polyLog_allHeadsHaveMeaning_real, fun E hE => rubi08_08Rule007XPowerTimesPolylogOfXPowerReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PolyLogDerivativeLaws.real hE)
    (PowerAlgebraLaws.real_with_heads E)⟩

theorem rubi08_08Rule007XPowerTimesPolylogOfXPowerReduction_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule007XPowerTimesPolylogOfXPowerReduction.heads rubi08_08Rule007XPowerTimesPolylogOfXPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨polyLog_allHeadsHaveMeaning_complex, fun E hE => rubi08_08Rule007XPowerTimesPolylogOfXPowerReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PolyLogDerivativeLaws.complex hE)
    (PowerAlgebraLaws.complex_with_heads E)⟩

theorem rubi08_08Rule008XPowerTimesPolylogOfXPowerReduction_holds_of_laws (K : PowerDerivativeLaws I P) (lc : PolyLogDerivativeLaws I L D) (A : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi08_08Rule008XPowerTimesPolylogOfXPowerReduction.conditions rubi08_08Rule008XPowerTimesPolylogOfXPowerReduction.body
      rubi08_08Rule008XPowerTimesPolylogOfXPowerReduction.result rubi08_08Rule008XPowerTimesPolylogOfXPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_08Rule008XPowerTimesPolylogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, lc.head, lc.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "d" = d, env "m" = m, env "n" = n, env "a" = a, env "b" = b, env "p" = p, env "q" = q at *
  obtain ⟨hm, ⟨hp, hq⟩, hD⟩ := hF
  have hdt := K.ne_zero _ _ hm.self_of_nhds
  have hd := left_ne_zero_of_mul hdt
  have ht := right_ne_zero_of_mul hdt
  have hm' := hm.mono fun _ h => K.defined_add_one h
  have hm1 : m + 1 ≠ 0 := fun h => hcs.1 (by linear_combination h)
  obtain ⟨-, -, -, -, -, -, hp0, hq0⟩ := hcs
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hM := K.hasDerivAt_const_mul_pow_div hm'.self_of_nhds
  have hL := lc.hasDerivAt_pow_pow (s := n) K hp.self_of_nhds hq.self_of_nhds
    hD.self_of_nhds (A.ne_zero _ _ hq.self_of_nhds)
  have H := ((hM.fun_mul hL).mul_const (q⁻¹ * (p⁻¹ * d⁻¹))).fun_add
    (hΦ.const_mul ((-1 + -m) * (q⁻¹ * p⁻¹)))
  refine H.congr_deriv ?_
  rw [K.pow_add_one m hdt]
  field_simp
  ring

theorem rubi08_08Rule008XPowerTimesPolylogOfXPowerReduction_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule008XPowerTimesPolylogOfXPowerReduction.heads rubi08_08Rule008XPowerTimesPolylogOfXPowerReduction .real :=
  ⟨polyLog_allHeadsHaveMeaning_real, fun E hE => rubi08_08Rule008XPowerTimesPolylogOfXPowerReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PolyLogDerivativeLaws.real hE)
    (PowerAlgebraLaws.real_with_heads E)⟩

theorem rubi08_08Rule008XPowerTimesPolylogOfXPowerReduction_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule008XPowerTimesPolylogOfXPowerReduction.heads rubi08_08Rule008XPowerTimesPolylogOfXPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨polyLog_allHeadsHaveMeaning_complex, fun E hE => rubi08_08Rule008XPowerTimesPolylogOfXPowerReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PolyLogDerivativeLaws.complex hE)
    (PowerAlgebraLaws.complex_with_heads E)⟩

theorem rubi08_08Rule004PolylogOfXPowerUnevaluated_holds_of_laws (lc : PolyLogDerivativeLaws I L D) :
    ReductionHoldsForAllExponents I P "x" rubi08_08Rule004PolylogOfXPowerUnevaluated.conditions rubi08_08Rule004PolylogOfXPowerUnevaluated.body
      rubi08_08Rule004PolylogOfXPowerUnevaluated.result rubi08_08Rule004PolylogOfXPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi08_08Rule004PolylogOfXPowerUnevaluated, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, lc.head, lc.dom] at hF ⊢
  exact hF

theorem rubi08_08Rule004PolylogOfXPowerUnevaluated_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule004PolylogOfXPowerUnevaluated.heads rubi08_08Rule004PolylogOfXPowerUnevaluated .real :=
  ⟨polyLog_allHeadsHaveMeaning_real, fun _ hE => rubi08_08Rule004PolylogOfXPowerUnevaluated_holds_of_laws (PolyLogDerivativeLaws.real hE)⟩

theorem rubi08_08Rule004PolylogOfXPowerUnevaluated_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule004PolylogOfXPowerUnevaluated.heads rubi08_08Rule004PolylogOfXPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨polyLog_allHeadsHaveMeaning_complex, fun _ hE => rubi08_08Rule004PolylogOfXPowerUnevaluated_holds_of_laws (PolyLogDerivativeLaws.complex hE)⟩

theorem rubi08_08Rule009XPowerTimesPolylogOfXPowerUnevaluated_holds_of_laws (lc : PolyLogDerivativeLaws I L D) :
    ReductionHoldsForAllExponents I P "x" rubi08_08Rule009XPowerTimesPolylogOfXPowerUnevaluated.conditions rubi08_08Rule009XPowerTimesPolylogOfXPowerUnevaluated.body
      rubi08_08Rule009XPowerTimesPolylogOfXPowerUnevaluated.result rubi08_08Rule009XPowerTimesPolylogOfXPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi08_08Rule009XPowerTimesPolylogOfXPowerUnevaluated, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, lc.head, lc.dom] at hF ⊢
  exact hF

theorem rubi08_08Rule009XPowerTimesPolylogOfXPowerUnevaluated_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule009XPowerTimesPolylogOfXPowerUnevaluated.heads rubi08_08Rule009XPowerTimesPolylogOfXPowerUnevaluated .real :=
  ⟨polyLog_allHeadsHaveMeaning_real, fun _ hE => rubi08_08Rule009XPowerTimesPolylogOfXPowerUnevaluated_holds_of_laws (PolyLogDerivativeLaws.real hE)⟩

theorem rubi08_08Rule009XPowerTimesPolylogOfXPowerUnevaluated_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule009XPowerTimesPolylogOfXPowerUnevaluated.heads rubi08_08Rule009XPowerTimesPolylogOfXPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨polyLog_allHeadsHaveMeaning_complex, fun _ hE => rubi08_08Rule009XPowerTimesPolylogOfXPowerUnevaluated_holds_of_laws (PolyLogDerivativeLaws.complex hE)⟩

/-- RUBI 8.8 #9, strengthened: `p` is free of `x`, and `p ≠ 0` and `q ≠ 0` are appended. -/
def rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReductionNondegenerate : CalculusRule where
  id := "integration.rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReductionNondegenerate"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "m")))) (.var "r")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "p"))) (.var "q")))]))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "m")))) (.var "r")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "p"))) (.var "q")))]))) (.pow (.app2 .mul (.var "p") (.var "q")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "m")) (.var "r")) (.pow (.app2 .mul (.var "p") (.var "q")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "m")))) (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.int 1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "p"))) (.var "q")))]))) (.pow (.var "x") (.int (-1)))))]
  independent := ["c", "m", "r", "n", "a", "b", "p", "q"]
  conditions := [.gt (.var "r") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "m") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "m")))]
  priority := 208024
  description := "RUBI 8.8 #9"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.8 Polylogarithm function:9" "8 Special functions/8.8 Polylogarithm function.m#9"

/-- The heads `rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReductionNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReductionNondegenerate.heads : List HeadSemantics := rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReduction.heads

theorem rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReductionNondegenerate_holds_of_laws (K : PowerDerivativeLaws I P) (lc : PolyLogDerivativeLaws I L D) (A : PowerAlgebraLaws I P)
    (G : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReductionNondegenerate.conditions rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReductionNondegenerate.body
      rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReductionNondegenerate.result rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, lc.head, lc.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "c" = c, env "m" = m, env "r" = r, env "n" = n, env "a" = a, env "b" = b, env "p" = p, env "q" = q at *
  obtain ⟨-, hp0, hq0, -⟩ := hcs
  obtain ⟨⟨⟨⟨hm, hl⟩, hr⟩, ⟨hp, hq⟩, hD⟩, hx⟩ := hF
  have ht := K.ne_zero _ _ hp.self_of_nhds
  have hr' := hr.mono fun _ h => K.defined_add_neg_one h
  have hln := K.ne_zero _ _ hr.self_of_nhds
  have hcm := G.ln_ne _ hl.self_of_nhds
  have hc := left_ne_zero_of_mul hcm
  have hxm := right_ne_zero_of_mul hcm
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hR := K.hasDerivAt_comp_div (f := fun v => I.ln (c * P.pow v m)) hr.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => c * P.pow v m) (G.ln _ hl.self_of_nhds)
      ((K.hasDerivAt_pow_div hm.self_of_nhds).const_mul c))
  have hL := lc.hasDerivAt_pow_pow (s := n) K hp.self_of_nhds hq.self_of_nhds
    hD.self_of_nhds (A.ne_zero _ _ hq.self_of_nhds)
  have H := ((hR.fun_mul hL).mul_const (q⁻¹ * p⁻¹)).fun_add
    (hΦ.const_mul (-(m * r * (q⁻¹ * p⁻¹))))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; ring)
  rw [K.pow_add_neg_one r hln]
  field_simp
  ring

theorem rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReductionNondegenerate_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReductionNondegenerate.heads rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReductionNondegenerate .real :=
  ⟨polyLog_allHeadsHaveMeaning_real, fun E hE => rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReductionNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PolyLogDerivativeLaws.real hE)
    (PowerAlgebraLaws.real_with_heads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cut of `ln(c x^m)`, over ℂ. -/
theorem rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReductionNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReductionNondegenerate.heads rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReductionNondegenerate .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) polyLog_allHeadsHaveMeaning_complex (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E hE => rubi08_08Rule010PowerOfLogOfXPowerTimesPolylogOfXPowerOverXReductionNondegenerate_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (PolyLogDerivativeLaws.complex_away_from_log_cut hE)
      (InterpretationLaws.complex_away_from_log_cut E).alg (LogDerivativeLaws.complex_away_from_log_cut E)

theorem rubi08_08Rule011PolylogOfLinearPowerReduction_holds_of_laws (K : PowerDerivativeLaws I P) (lc : PolyLogDerivativeLaws I L D) (A : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi08_08Rule011PolylogOfLinearPowerReduction.conditions rubi08_08Rule011PolylogOfLinearPowerReduction.body
      rubi08_08Rule011PolylogOfLinearPowerReduction.result rubi08_08Rule011PolylogOfLinearPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_08Rule011PolylogOfLinearPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, lc.head, lc.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hp, hD⟩ := hF
  have hu := K.ne_zero _ _ hp.self_of_nhds
  have hu' := hp.mono fun x hx => (Or.inl (K.ne_zero _ _ hx) :
    ¬a + b * x = 0 ∨ P.powDefined (a + b * x) (-1))
  refine ⟨by tauto, fun Φ hΦ hΨ => ⟨by tauto, ?_⟩⟩
  have hL := lc.hasDerivAt_affine_pow (s := n + -1) K hp.self_of_nhds hD.self_of_nhds
    (A.ne_zero _ _ hp.self_of_nhds)
  rw [neg_add_cancel_right] at hL
  have H := (((hasDerivAt_id' t).fun_mul hL).fun_add (hΦ.const_mul (-p))).fun_add
    (hΨ.const_mul (a * p))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; ring)
  field_simp
  ring

theorem rubi08_08Rule011PolylogOfLinearPowerReduction_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule011PolylogOfLinearPowerReduction.heads rubi08_08Rule011PolylogOfLinearPowerReduction .real :=
  ⟨polyLog_allHeadsHaveMeaning_real, fun E hE => rubi08_08Rule011PolylogOfLinearPowerReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PolyLogDerivativeLaws.real hE)
    (PowerAlgebraLaws.real_with_heads E)⟩

theorem rubi08_08Rule011PolylogOfLinearPowerReduction_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule011PolylogOfLinearPowerReduction.heads rubi08_08Rule011PolylogOfLinearPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨polyLog_allHeadsHaveMeaning_complex, fun E hE => rubi08_08Rule011PolylogOfLinearPowerReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PolyLogDerivativeLaws.complex hE)
    (PowerAlgebraLaws.complex_with_heads E)⟩

theorem rubi08_08Rule018LogOfLinearTimesPolylogOverXClosedForm_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (lc : PolyLogDerivativeLaws I L D) :
    AntiderivativeHoldsForAllExponents I P "x" rubi08_08Rule018LogOfLinearTimesPolylogOverXClosedForm.conditions rubi08_08Rule018LogOfLinearTimesPolylogOverXClosedForm.body
      rubi08_08Rule018LogOfLinearTimesPolylogOverXClosedForm.result := by
  intro env hcs t hF
  simp [rubi08_08Rule018LogOfLinearTimesPolylogOverXClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, lc.head, lc.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "c" = c, env "e" = e at *
  obtain rfl : e = -c := by linear_combination hcs.1
  obtain ⟨⟨hl, hD⟩, hx⟩ := hF
  have ht := K.ne_zero_of_ne_zero_or_powDefined_neg_one hx.self_of_nhds
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  refine ⟨by tauto, ?_⟩
  have hL := lc.hasDerivAt_const_mul_comp (g := fun v => v) (s := 1) hD.self_of_nhds ht (hasDerivAt_id' t)
  rw [one_add_one_eq_two, lc.one _ hD.self_of_nhds] at hL
  have H := ((hL.fun_pow 2).mul_const (2 : 𝕜)⁻¹).fun_neg
  simp only [K.pow_two]
  refine H.congr_deriv ?_
  rw [show 1 + -c * t = 1 - c * t by ring]
  push_cast
  field_simp

theorem rubi08_08Rule018LogOfLinearTimesPolylogOverXClosedForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule018LogOfLinearTimesPolylogOverXClosedForm.heads rubi08_08Rule018LogOfLinearTimesPolylogOverXClosedForm .real :=
  ⟨polyLog_allHeadsHaveMeaning_real, fun E hE => rubi08_08Rule018LogOfLinearTimesPolylogOverXClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PolyLogDerivativeLaws.real hE)⟩

theorem rubi08_08Rule018LogOfLinearTimesPolylogOverXClosedForm_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule018LogOfLinearTimesPolylogOverXClosedForm.heads rubi08_08Rule018LogOfLinearTimesPolylogOverXClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨polyLog_allHeadsHaveMeaning_complex, fun E hE => rubi08_08Rule018LogOfLinearTimesPolylogOverXClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PolyLogDerivativeLaws.complex hE)⟩

theorem rubi08_08Rule019LinearInLogOfLinearTimesPolylogOverXExpansion_holds_of_laws (K : PowerDerivativeLaws I P) (lc : PolyLogDerivativeLaws I L D) :
    ReductionHoldsForAllExponents I P "x" rubi08_08Rule019LinearInLogOfLinearTimesPolylogOverXExpansion.conditions rubi08_08Rule019LinearInLogOfLinearTimesPolylogOverXExpansion.body
      rubi08_08Rule019LinearInLogOfLinearTimesPolylogOverXExpansion.result rubi08_08Rule019LinearInLogOfLinearTimesPolylogOverXExpansion.integrals := by
  intro env hcs t hF
  simp [rubi08_08Rule019LinearInLogOfLinearTimesPolylogOverXExpansion, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, lc.head, lc.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "c" = c, env "e" = e, env "g" = g, env "h" = h at *
  refine ⟨by tauto, fun Φ hΦ hΨ => ?_⟩
  refine ((hΦ.const_mul g).fun_add (hΨ.const_mul h)).congr_deriv ?_
  ring

theorem rubi08_08Rule019LinearInLogOfLinearTimesPolylogOverXExpansion_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule019LinearInLogOfLinearTimesPolylogOverXExpansion.heads rubi08_08Rule019LinearInLogOfLinearTimesPolylogOverXExpansion .real :=
  ⟨polyLog_allHeadsHaveMeaning_real, fun E hE => rubi08_08Rule019LinearInLogOfLinearTimesPolylogOverXExpansion_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PolyLogDerivativeLaws.real hE)⟩

theorem rubi08_08Rule019LinearInLogOfLinearTimesPolylogOverXExpansion_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule019LinearInLogOfLinearTimesPolylogOverXExpansion.heads rubi08_08Rule019LinearInLogOfLinearTimesPolylogOverXExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨polyLog_allHeadsHaveMeaning_complex, fun E hE => rubi08_08Rule019LinearInLogOfLinearTimesPolylogOverXExpansion_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PolyLogDerivativeLaws.complex hE)⟩

theorem rubi08_08Rule025PolylogOfExpPowerClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (lc : PolyLogDerivativeLaws I L D) (A : PowerAlgebraLaws I P)
    (B : BaseLogarithm I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi08_08Rule025PolylogOfExpPowerClosedForm.conditions rubi08_08Rule025PolylogOfExpPowerClosedForm.body
      rubi08_08Rule025PolylogOfExpPowerClosedForm.result := by
  intro env hcs t hF
  simp [rubi08_08Rule025PolylogOfExpPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, lc.head, lc.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "n" = n, env "d" = d, env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨-, hc, hb, hp0, hF1⟩ := hcs
  obtain ⟨⟨hE, hp⟩, hD⟩ := hF
  obtain ⟨hF0, hl⟩ := B hc hb hF1 hE
  refine ⟨by tauto, ?_⟩
  have H := (lc.hasDerivAt_exp_pow (s := n) K A hF0 hp.self_of_nhds hD.self_of_nhds).mul_const
    ((I.ln F)⁻¹ * (p⁻¹ * (c⁻¹ * b⁻¹)))
  refine H.congr_deriv ?_
  field_simp

theorem rubi08_08Rule025PolylogOfExpPowerClosedForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule025PolylogOfExpPowerClosedForm.heads rubi08_08Rule025PolylogOfExpPowerClosedForm .real :=
  ⟨polyLog_allHeadsHaveMeaning_real, fun E hE => rubi08_08Rule025PolylogOfExpPowerClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PolyLogDerivativeLaws.real hE)
    (PowerAlgebraLaws.real_with_heads E) (BaseLogarithm.realWithHeads E)⟩

theorem rubi08_08Rule025PolylogOfExpPowerClosedForm_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule025PolylogOfExpPowerClosedForm.heads rubi08_08Rule025PolylogOfExpPowerClosedForm .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  ⟨polyLog_allHeadsHaveMeaning_complex, fun E hE => rubi08_08Rule025PolylogOfExpPowerClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PolyLogDerivativeLaws.complex hE)
    (PowerAlgebraLaws.complex_with_heads E) (BaseLogarithm.complexWithHeads E)⟩

theorem rubi08_08Rule026LinearPowerTimesPolylogOfExpPowerReduction_holds_of_laws (K : PowerDerivativeLaws I P) (lc : PolyLogDerivativeLaws I L D) (A : PowerAlgebraLaws I P)
    (B : BaseLogarithm I P) :
    ReductionHoldsForAllExponents I P "x" rubi08_08Rule026LinearPowerTimesPolylogOfExpPowerReduction.conditions rubi08_08Rule026LinearPowerTimesPolylogOfExpPowerReduction.body
      rubi08_08Rule026LinearPowerTimesPolylogOfExpPowerReduction.result rubi08_08Rule026LinearPowerTimesPolylogOfExpPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_08Rule026LinearPowerTimesPolylogOfExpPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, lc.head, lc.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "d" = d, env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨-, -, -, hc, hb, hp0, hF1⟩ := hcs
  obtain ⟨hm, ⟨hE, hp⟩, hD⟩ := hF
  obtain ⟨hF0, hl⟩ := B hc hb hF1 hE
  have hu := K.ne_zero _ _ hm.self_of_nhds
  have hm' := hm.mono fun _ h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hL := lc.hasDerivAt_exp_pow (s := n) K A hF0 hp.self_of_nhds hD.self_of_nhds
  have H := (((K.hasDerivAt_affine_pow_div hm.self_of_nhds).fun_mul hL).mul_const
    ((I.ln F)⁻¹ * (p⁻¹ * (c⁻¹ * b⁻¹)))).fun_add
    (hΦ.const_mul (-(f * m * ((I.ln F)⁻¹ * (p⁻¹ * (c⁻¹ * b⁻¹))))))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; ring)
  rw [K.pow_add_neg_one m hu]
  field_simp
  ring

theorem rubi08_08Rule026LinearPowerTimesPolylogOfExpPowerReduction_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule026LinearPowerTimesPolylogOfExpPowerReduction.heads rubi08_08Rule026LinearPowerTimesPolylogOfExpPowerReduction .real :=
  ⟨polyLog_allHeadsHaveMeaning_real, fun E hE => rubi08_08Rule026LinearPowerTimesPolylogOfExpPowerReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PolyLogDerivativeLaws.real hE)
    (PowerAlgebraLaws.real_with_heads E) (BaseLogarithm.realWithHeads E)⟩

theorem rubi08_08Rule026LinearPowerTimesPolylogOfExpPowerReduction_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule026LinearPowerTimesPolylogOfExpPowerReduction.heads rubi08_08Rule026LinearPowerTimesPolylogOfExpPowerReduction .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  ⟨polyLog_allHeadsHaveMeaning_complex, fun E hE => rubi08_08Rule026LinearPowerTimesPolylogOfExpPowerReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PolyLogDerivativeLaws.complex hE)
    (PowerAlgebraLaws.complex_with_heads E) (BaseLogarithm.complexWithHeads E)⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi08_08Rule024XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule024XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearUnevaluated.heads rubi08_08Rule024XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_08Rule024XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearUnevaluated.heads, Heads.isPolynomial, Heads.polyLog], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi08_08Rule024XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule024XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearUnevaluated.heads rubi08_08Rule024XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_08Rule024XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearUnevaluated.heads, Heads.isPolynomial, Heads.polyLog], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

end OSR.Rubi
