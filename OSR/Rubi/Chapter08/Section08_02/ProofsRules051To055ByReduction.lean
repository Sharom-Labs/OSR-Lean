module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_02.StatedRules051To055OfFresnelSAndFresnelCOfLinearInLog
public import OSR.Toolkit.ErrorIntegrals
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.HypergeometricIntegrals
import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 8.2: proofs (core v2 layout, docs/core-v2.md)

`FresnelS` and `FresnelC` of `d (a + b ln (c x^n))`, over ℝ. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- RUBI 8.2 #51, in any interpretation with these laws. -/
theorem rubi08_02Rule051FresnelSOfLinearInLogOfXPowerReduction_holds_of_laws (K : PowerDerivativeLaws I P)
    (L : LogDerivativeLaws I) {G : 𝕜 → 𝕜} (hS : FresnelSHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_02Rule051FresnelSOfLinearInLogOfXPowerReduction.conditions rubi08_02Rule051FresnelSOfLinearInLogOfXPowerReduction.body rubi08_02Rule051FresnelSOfLinearInLogOfXPowerReduction.result rubi08_02Rule051FresnelSOfLinearInLogOfXPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_02Rule051FresnelSOfLinearInLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hS.head, hS.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  casesm* _ ∧ _
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hl : ∀ᶠ x in 𝓝 t, I.lnDefined (c * P.pow x n) := ‹_›
  have h0 : t ≠ 0 := K.ne_zero _ _ hn.self_of_nhds
  have hu := (((ln_pow_deriv K L hn.self_of_nhds hl.self_of_nhds).const_mul b).const_add a).const_mul d
  have hg := hS.comp hu
  have ht := hasDerivAt_id' t
  refine ⟨⟨hn, hl⟩, fun Φ H1 => ⟨⟨hn, hl⟩, ?_⟩⟩
  deriv_sum
  field_simp
  ring

/-- RUBI 8.2 #51, over ℝ. -/
theorem rubi08_02Rule051FresnelSOfLinearInLogOfXPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule051FresnelSOfLinearInLogOfXPowerReduction.heads rubi08_02Rule051FresnelSOfLinearInLogOfXPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule051FresnelSOfLinearInLogOfXPowerReduction.heads, Heads.fresnelS], fun E hE => rubi08_02Rule051FresnelSOfLinearInLogOfXPowerReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)
    (FresnelSHeadHasItsMeaning.real (by simp [rubi08_02Rule051FresnelSOfLinearInLogOfXPowerReduction.heads]) hE)⟩

/-- RUBI 8.2 #52, in any interpretation with these laws. -/
theorem rubi08_02Rule052FresnelCOfLinearInLogOfXPowerReduction_holds_of_laws (K : PowerDerivativeLaws I P)
    (L : LogDerivativeLaws I) {G : 𝕜 → 𝕜} (hC : FresnelCHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_02Rule052FresnelCOfLinearInLogOfXPowerReduction.conditions rubi08_02Rule052FresnelCOfLinearInLogOfXPowerReduction.body rubi08_02Rule052FresnelCOfLinearInLogOfXPowerReduction.result rubi08_02Rule052FresnelCOfLinearInLogOfXPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_02Rule052FresnelCOfLinearInLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hC.head, hC.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  casesm* _ ∧ _
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hl : ∀ᶠ x in 𝓝 t, I.lnDefined (c * P.pow x n) := ‹_›
  have h0 : t ≠ 0 := K.ne_zero _ _ hn.self_of_nhds
  have hu := (((ln_pow_deriv K L hn.self_of_nhds hl.self_of_nhds).const_mul b).const_add a).const_mul d
  have hg := hC.comp hu
  have ht := hasDerivAt_id' t
  refine ⟨⟨hn, hl⟩, fun Φ H1 => ⟨⟨hn, hl⟩, ?_⟩⟩
  deriv_sum
  field_simp
  ring

/-- RUBI 8.2 #52, over ℝ. -/
theorem rubi08_02Rule052FresnelCOfLinearInLogOfXPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule052FresnelCOfLinearInLogOfXPowerReduction.heads rubi08_02Rule052FresnelCOfLinearInLogOfXPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule052FresnelCOfLinearInLogOfXPowerReduction.heads, Heads.fresnelC], fun E hE => rubi08_02Rule052FresnelCOfLinearInLogOfXPowerReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)
    (FresnelCHeadHasItsMeaning.real (by simp [rubi08_02Rule052FresnelCOfLinearInLogOfXPowerReduction.heads]) hE)⟩

/-- RUBI 8.2 #54, in any interpretation with these laws. -/
theorem rubi08_02Rule054XPowerTimesFresnelSOfLinearInLogOfXPowerReduction_holds_of_laws (K : PowerDerivativeLaws I P)
    (L : LogDerivativeLaws I) {G : 𝕜 → 𝕜} (hS : FresnelSHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_02Rule054XPowerTimesFresnelSOfLinearInLogOfXPowerReduction.conditions rubi08_02Rule054XPowerTimesFresnelSOfLinearInLogOfXPowerReduction.body rubi08_02Rule054XPowerTimesFresnelSOfLinearInLogOfXPowerReduction.result rubi08_02Rule054XPowerTimesFresnelSOfLinearInLogOfXPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_02Rule054XPowerTimesFresnelSOfLinearInLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hS.head, hS.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "e" = e, env "m" = m, env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  casesm* _ ∧ _
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hl : ∀ᶠ x in 𝓝 t, I.lnDefined (c * P.pow x n) := ‹_›
  have h0 : t ≠ 0 := K.ne_zero _ _ hn.self_of_nhds
  have hu := (((ln_pow_deriv K L hn.self_of_nhds hl.self_of_nhds).const_mul b).const_add a).const_mul d
  have hg := hS.comp hu
  have hq : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) m := ‹_›
  have hm : m + 1 ≠ 0 := fun e => ‹¬m = -1› (eq_neg_of_add_eq_zero_left e)
  have h1 := eventually_pow_defined_of_int_shift K 1 hq (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_const_mul_pow_sub_one h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have e1 := K.pow_add_one m (K.ne_zero _ _ hq.self_of_nhds)
  refine ⟨⟨hq, hn, hl⟩, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  rw [e1]
  field_simp
  ring

/-- RUBI 8.2 #54, over ℝ. -/
theorem rubi08_02Rule054XPowerTimesFresnelSOfLinearInLogOfXPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule054XPowerTimesFresnelSOfLinearInLogOfXPowerReduction.heads rubi08_02Rule054XPowerTimesFresnelSOfLinearInLogOfXPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule054XPowerTimesFresnelSOfLinearInLogOfXPowerReduction.heads, Heads.fresnelS], fun E hE => rubi08_02Rule054XPowerTimesFresnelSOfLinearInLogOfXPowerReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)
    (FresnelSHeadHasItsMeaning.real (by simp [rubi08_02Rule054XPowerTimesFresnelSOfLinearInLogOfXPowerReduction.heads]) hE)⟩

/-- RUBI 8.2 #55, in any interpretation with these laws. -/
theorem rubi08_02Rule055XPowerTimesFresnelCOfLinearInLogOfXPowerReduction_holds_of_laws (K : PowerDerivativeLaws I P)
    (L : LogDerivativeLaws I) {G : 𝕜 → 𝕜} (hC : FresnelCHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_02Rule055XPowerTimesFresnelCOfLinearInLogOfXPowerReduction.conditions rubi08_02Rule055XPowerTimesFresnelCOfLinearInLogOfXPowerReduction.body rubi08_02Rule055XPowerTimesFresnelCOfLinearInLogOfXPowerReduction.result rubi08_02Rule055XPowerTimesFresnelCOfLinearInLogOfXPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_02Rule055XPowerTimesFresnelCOfLinearInLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hC.head, hC.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "e" = e, env "m" = m, env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  casesm* _ ∧ _
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hl : ∀ᶠ x in 𝓝 t, I.lnDefined (c * P.pow x n) := ‹_›
  have h0 : t ≠ 0 := K.ne_zero _ _ hn.self_of_nhds
  have hu := (((ln_pow_deriv K L hn.self_of_nhds hl.self_of_nhds).const_mul b).const_add a).const_mul d
  have hg := hC.comp hu
  have hq : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) m := ‹_›
  have hm : m + 1 ≠ 0 := fun e => ‹¬m = -1› (eq_neg_of_add_eq_zero_left e)
  have h1 := eventually_pow_defined_of_int_shift K 1 hq (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_const_mul_pow_sub_one h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have e1 := K.pow_add_one m (K.ne_zero _ _ hq.self_of_nhds)
  refine ⟨⟨hq, hn, hl⟩, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  rw [e1]
  field_simp
  ring

/-- RUBI 8.2 #55, over ℝ. -/
theorem rubi08_02Rule055XPowerTimesFresnelCOfLinearInLogOfXPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule055XPowerTimesFresnelCOfLinearInLogOfXPowerReduction.heads rubi08_02Rule055XPowerTimesFresnelCOfLinearInLogOfXPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule055XPowerTimesFresnelCOfLinearInLogOfXPowerReduction.heads, Heads.fresnelC], fun E hE => rubi08_02Rule055XPowerTimesFresnelCOfLinearInLogOfXPowerReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)
    (FresnelCHeadHasItsMeaning.real (by simp [rubi08_02Rule055XPowerTimesFresnelCOfLinearInLogOfXPowerReduction.heads]) hE)⟩

end

/-! ### Off the branch cuts -/

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rubi08_02Rule051FresnelSOfLinearInLogOfXPowerReduction` over ℂ, off the branch cuts. -/
theorem rubi08_02Rule051FresnelSOfLinearInLogOfXPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule051FresnelSOfLinearInLogOfXPowerReduction.heads rubi08_02Rule051FresnelSOfLinearInLogOfXPowerReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi08_02Rule051FresnelSOfLinearInLogOfXPowerReduction.heads, Heads.fresnelS])
    (fun E _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi08_02Rule051FresnelSOfLinearInLogOfXPowerReduction]) (by simp [rubi08_02Rule051FresnelSOfLinearInLogOfXPowerReduction])
      (by decide) (by decide))
    fun E hE => let H := FresnelSHeadHasItsMeaning.complex (by simp [rubi08_02Rule051FresnelSOfLinearInLogOfXPowerReduction.heads]) hE
      rubi08_02Rule051FresnelSOfLinearInLogOfXPowerReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (LogDerivativeLaws.complex_away_from_log_cut E) ⟨H.head, H.dom, H.deriv⟩

/-- `rubi08_02Rule052FresnelCOfLinearInLogOfXPowerReduction` over ℂ, off the branch cuts. -/
theorem rubi08_02Rule052FresnelCOfLinearInLogOfXPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule052FresnelCOfLinearInLogOfXPowerReduction.heads rubi08_02Rule052FresnelCOfLinearInLogOfXPowerReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi08_02Rule052FresnelCOfLinearInLogOfXPowerReduction.heads, Heads.fresnelC])
    (fun E _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi08_02Rule052FresnelCOfLinearInLogOfXPowerReduction]) (by simp [rubi08_02Rule052FresnelCOfLinearInLogOfXPowerReduction])
      (by decide) (by decide))
    fun E hE => let L := InterpretationLaws.complex_away_from_log_cut E
      let H := FresnelCHeadHasItsMeaning.complex (by simp [rubi08_02Rule052FresnelCOfLinearInLogOfXPowerReduction.heads]) hE
      rubi08_02Rule052FresnelCOfLinearInLogOfXPowerReduction_holds_of_laws L.pow (LogDerivativeLaws.complex_away_from_log_cut E) ⟨H.head, H.dom, H.deriv⟩

/-- `rubi08_02Rule054XPowerTimesFresnelSOfLinearInLogOfXPowerReduction` over ℂ, off the branch cuts. -/
theorem rubi08_02Rule054XPowerTimesFresnelSOfLinearInLogOfXPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule054XPowerTimesFresnelSOfLinearInLogOfXPowerReduction.heads rubi08_02Rule054XPowerTimesFresnelSOfLinearInLogOfXPowerReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi08_02Rule054XPowerTimesFresnelSOfLinearInLogOfXPowerReduction.heads, Heads.fresnelS])
    (fun E _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi08_02Rule054XPowerTimesFresnelSOfLinearInLogOfXPowerReduction]) (by simp [rubi08_02Rule054XPowerTimesFresnelSOfLinearInLogOfXPowerReduction])
      (by decide) (by decide))
    fun E hE => let L := InterpretationLaws.complex_away_from_log_cut E
      let H := FresnelSHeadHasItsMeaning.complex (by simp [rubi08_02Rule054XPowerTimesFresnelSOfLinearInLogOfXPowerReduction.heads]) hE
      rubi08_02Rule054XPowerTimesFresnelSOfLinearInLogOfXPowerReduction_holds_of_laws L.pow (LogDerivativeLaws.complex_away_from_log_cut E) ⟨H.head, H.dom, H.deriv⟩

/-- `rubi08_02Rule055XPowerTimesFresnelCOfLinearInLogOfXPowerReduction` over ℂ, off the branch cuts. -/
theorem rubi08_02Rule055XPowerTimesFresnelCOfLinearInLogOfXPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule055XPowerTimesFresnelCOfLinearInLogOfXPowerReduction.heads rubi08_02Rule055XPowerTimesFresnelCOfLinearInLogOfXPowerReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi08_02Rule055XPowerTimesFresnelCOfLinearInLogOfXPowerReduction.heads, Heads.fresnelC])
    (fun E _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi08_02Rule055XPowerTimesFresnelCOfLinearInLogOfXPowerReduction]) (by simp [rubi08_02Rule055XPowerTimesFresnelCOfLinearInLogOfXPowerReduction])
      (by decide) (by decide))
    fun E hE => let L := InterpretationLaws.complex_away_from_log_cut E
      let H := FresnelCHeadHasItsMeaning.complex (by simp [rubi08_02Rule055XPowerTimesFresnelCOfLinearInLogOfXPowerReduction.heads]) hE
      rubi08_02Rule055XPowerTimesFresnelCOfLinearInLogOfXPowerReduction_holds_of_laws L.pow (LogDerivativeLaws.complex_away_from_log_cut E) ⟨H.head, H.dom, H.deriv⟩

end

end OSR.Rubi
