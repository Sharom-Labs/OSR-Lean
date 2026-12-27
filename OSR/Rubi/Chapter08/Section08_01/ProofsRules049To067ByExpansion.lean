module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_01.StatedRules049To055OfErfErfcAndErfiOfLinearInLog
public import OSR.Rubi.Chapter08.Section08_01.StatedRules056To067OfSinCosSinhOrCoshTimesErfErfcAndErfi
public import OSR.Toolkit.ErrorIntegrals
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.HypergeometricIntegrals
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 8.1: proofs (core v2 layout, docs/core-v2.md)

`Erf`, `Erfc`, and `Erfi` of `d (a + b ln (c x^n))` over ℝ, and products of `Erf`, `Erfc`, or `Erfi` with
the sine, the cosine (over ℂ), the hyperbolic sine, and the hyperbolic cosine of `c + d x^2`. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- RUBI 8.1 #49, in any interpretation with these laws. -/
theorem rubi08_01Rule049ErfOfLinearInLogOfXPowerReduction_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (L : LogDerivativeLaws I) (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hE : ErfHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule049ErfOfLinearInLogOfXPowerReduction.conditions rubi08_01Rule049ErfOfLinearInLogOfXPowerReduction.body rubi08_01Rule049ErfOfLinearInLogOfXPowerReduction.result rubi08_01Rule049ErfOfLinearInLogOfXPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_01Rule049ErfOfLinearInLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hE.head, hE.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  casesm* _ ∧ _
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hl : ∀ᶠ x in 𝓝 t, I.lnDefined (c * P.pow x n) := ‹_›
  have h0 : t ≠ 0 := K.ne_zero _ _ hn.self_of_nhds
  have hu := (((ln_pow_deriv K L hn.self_of_nhds hl.self_of_nhds).const_mul b).const_add a).const_mul d
  have hg := hE.comp hu
  have ht := hasDerivAt_id' t
  refine ⟨⟨hn, hl⟩, fun Φ H1 => ⟨⟨hn, hl⟩, ?_⟩⟩
  deriv_sum
  field_simp
  ring

/-- RUBI 8.1 #49, over ℝ. -/
theorem rubi08_01Rule049ErfOfLinearInLogOfXPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule049ErfOfLinearInLogOfXPowerReduction.heads rubi08_01Rule049ErfOfLinearInLogOfXPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule049ErfOfLinearInLogOfXPowerReduction.heads, Heads.erf], fun E hE => rubi08_01Rule049ErfOfLinearInLogOfXPowerReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E) (SignSymmetryLaws.real E)
    (ErfHeadHasItsMeaning.real (by simp [rubi08_01Rule049ErfOfLinearInLogOfXPowerReduction.heads]) hE)⟩

/-- RUBI 8.1 #50, in any interpretation with these laws. -/
theorem rubi08_01Rule050ErfcOfLinearInLogOfXPowerReduction_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (L : LogDerivativeLaws I) (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hEc : ErfcHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule050ErfcOfLinearInLogOfXPowerReduction.conditions rubi08_01Rule050ErfcOfLinearInLogOfXPowerReduction.body rubi08_01Rule050ErfcOfLinearInLogOfXPowerReduction.result rubi08_01Rule050ErfcOfLinearInLogOfXPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_01Rule050ErfcOfLinearInLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hEc.head, hEc.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  casesm* _ ∧ _
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hl : ∀ᶠ x in 𝓝 t, I.lnDefined (c * P.pow x n) := ‹_›
  have h0 : t ≠ 0 := K.ne_zero _ _ hn.self_of_nhds
  have hu := (((ln_pow_deriv K L hn.self_of_nhds hl.self_of_nhds).const_mul b).const_add a).const_mul d
  have hg := hEc.comp hu
  have ht := hasDerivAt_id' t
  refine ⟨⟨hn, hl⟩, fun Φ H1 => ⟨⟨hn, hl⟩, ?_⟩⟩
  deriv_sum
  field_simp
  ring

/-- RUBI 8.1 #50, over ℝ. -/
theorem rubi08_01Rule050ErfcOfLinearInLogOfXPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule050ErfcOfLinearInLogOfXPowerReduction.heads rubi08_01Rule050ErfcOfLinearInLogOfXPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule050ErfcOfLinearInLogOfXPowerReduction.heads, Heads.erfc], fun E hE => rubi08_01Rule050ErfcOfLinearInLogOfXPowerReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E) (SignSymmetryLaws.real E)
    (ErfcHeadHasItsMeaning.real (by simp [rubi08_01Rule050ErfcOfLinearInLogOfXPowerReduction.heads]) hE)⟩

/-- RUBI 8.1 #51, in any interpretation with these laws. -/
theorem rubi08_01Rule051ErfiOfLinearInLogOfXPowerReduction_holds_of_laws (K : PowerDerivativeLaws I P)
    (L : LogDerivativeLaws I) (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hEi : ErfiHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule051ErfiOfLinearInLogOfXPowerReduction.conditions rubi08_01Rule051ErfiOfLinearInLogOfXPowerReduction.body rubi08_01Rule051ErfiOfLinearInLogOfXPowerReduction.result rubi08_01Rule051ErfiOfLinearInLogOfXPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_01Rule051ErfiOfLinearInLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hEi.head, hEi.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  casesm* _ ∧ _
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hl : ∀ᶠ x in 𝓝 t, I.lnDefined (c * P.pow x n) := ‹_›
  have h0 : t ≠ 0 := K.ne_zero _ _ hn.self_of_nhds
  have hu := (((ln_pow_deriv K L hn.self_of_nhds hl.self_of_nhds).const_mul b).const_add a).const_mul d
  have hg := hEi.comp hu
  have ht := hasDerivAt_id' t
  refine ⟨⟨hn, hl⟩, fun Φ H1 => ⟨⟨hn, hl⟩, ?_⟩⟩
  deriv_sum
  field_simp
  ring

/-- RUBI 8.1 #51, over ℝ. -/
theorem rubi08_01Rule051ErfiOfLinearInLogOfXPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule051ErfiOfLinearInLogOfXPowerReduction.heads rubi08_01Rule051ErfiOfLinearInLogOfXPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule051ErfiOfLinearInLogOfXPowerReduction.heads, Heads.erfi], fun E hE => rubi08_01Rule051ErfiOfLinearInLogOfXPowerReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E) (SignSymmetryLaws.real E)
    (ErfiHeadHasItsMeaning.real (by simp [rubi08_01Rule051ErfiOfLinearInLogOfXPowerReduction.heads]) hE)⟩

/-- RUBI 8.1 #53, in any interpretation with these laws. -/
theorem rubi08_01Rule053XPowerTimesErfOfLinearInLogOfXPowerReduction_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (L : LogDerivativeLaws I) (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hE : ErfHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule053XPowerTimesErfOfLinearInLogOfXPowerReduction.conditions rubi08_01Rule053XPowerTimesErfOfLinearInLogOfXPowerReduction.body rubi08_01Rule053XPowerTimesErfOfLinearInLogOfXPowerReduction.result rubi08_01Rule053XPowerTimesErfOfLinearInLogOfXPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_01Rule053XPowerTimesErfOfLinearInLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hE.head, hE.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "e" = e, env "m" = m, env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  casesm* _ ∧ _
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hl : ∀ᶠ x in 𝓝 t, I.lnDefined (c * P.pow x n) := ‹_›
  have h0 : t ≠ 0 := K.ne_zero _ _ hn.self_of_nhds
  have hu := (((ln_pow_deriv K L hn.self_of_nhds hl.self_of_nhds).const_mul b).const_add a).const_mul d
  have hg := hE.comp hu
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

/-- RUBI 8.1 #53, over ℝ. -/
theorem rubi08_01Rule053XPowerTimesErfOfLinearInLogOfXPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule053XPowerTimesErfOfLinearInLogOfXPowerReduction.heads rubi08_01Rule053XPowerTimesErfOfLinearInLogOfXPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule053XPowerTimesErfOfLinearInLogOfXPowerReduction.heads, Heads.erf], fun E hE => rubi08_01Rule053XPowerTimesErfOfLinearInLogOfXPowerReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E) (SignSymmetryLaws.real E)
    (ErfHeadHasItsMeaning.real (by simp [rubi08_01Rule053XPowerTimesErfOfLinearInLogOfXPowerReduction.heads]) hE)⟩

/-- RUBI 8.1 #54, in any interpretation with these laws. -/
theorem rubi08_01Rule054XPowerTimesErfcOfLinearInLogOfXPowerReduction_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (L : LogDerivativeLaws I) (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hEc : ErfcHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule054XPowerTimesErfcOfLinearInLogOfXPowerReduction.conditions rubi08_01Rule054XPowerTimesErfcOfLinearInLogOfXPowerReduction.body rubi08_01Rule054XPowerTimesErfcOfLinearInLogOfXPowerReduction.result rubi08_01Rule054XPowerTimesErfcOfLinearInLogOfXPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_01Rule054XPowerTimesErfcOfLinearInLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hEc.head, hEc.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "e" = e, env "m" = m, env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  casesm* _ ∧ _
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hl : ∀ᶠ x in 𝓝 t, I.lnDefined (c * P.pow x n) := ‹_›
  have h0 : t ≠ 0 := K.ne_zero _ _ hn.self_of_nhds
  have hu := (((ln_pow_deriv K L hn.self_of_nhds hl.self_of_nhds).const_mul b).const_add a).const_mul d
  have hg := hEc.comp hu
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

/-- RUBI 8.1 #54, over ℝ. -/
theorem rubi08_01Rule054XPowerTimesErfcOfLinearInLogOfXPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule054XPowerTimesErfcOfLinearInLogOfXPowerReduction.heads rubi08_01Rule054XPowerTimesErfcOfLinearInLogOfXPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule054XPowerTimesErfcOfLinearInLogOfXPowerReduction.heads, Heads.erfc], fun E hE => rubi08_01Rule054XPowerTimesErfcOfLinearInLogOfXPowerReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E) (SignSymmetryLaws.real E)
    (ErfcHeadHasItsMeaning.real (by simp [rubi08_01Rule054XPowerTimesErfcOfLinearInLogOfXPowerReduction.heads]) hE)⟩

/-- RUBI 8.1 #55, in any interpretation with these laws. -/
theorem rubi08_01Rule055XPowerTimesErfiOfLinearInLogOfXPowerReduction_holds_of_laws (K : PowerDerivativeLaws I P)
    (L : LogDerivativeLaws I) (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hEi : ErfiHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule055XPowerTimesErfiOfLinearInLogOfXPowerReduction.conditions rubi08_01Rule055XPowerTimesErfiOfLinearInLogOfXPowerReduction.body rubi08_01Rule055XPowerTimesErfiOfLinearInLogOfXPowerReduction.result rubi08_01Rule055XPowerTimesErfiOfLinearInLogOfXPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_01Rule055XPowerTimesErfiOfLinearInLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hEi.head, hEi.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "e" = e, env "m" = m, env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  casesm* _ ∧ _
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hl : ∀ᶠ x in 𝓝 t, I.lnDefined (c * P.pow x n) := ‹_›
  have h0 : t ≠ 0 := K.ne_zero _ _ hn.self_of_nhds
  have hu := (((ln_pow_deriv K L hn.self_of_nhds hl.self_of_nhds).const_mul b).const_add a).const_mul d
  have hg := hEi.comp hu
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

/-- RUBI 8.1 #55, over ℝ. -/
theorem rubi08_01Rule055XPowerTimesErfiOfLinearInLogOfXPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule055XPowerTimesErfiOfLinearInLogOfXPowerReduction.heads rubi08_01Rule055XPowerTimesErfiOfLinearInLogOfXPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule055XPowerTimesErfiOfLinearInLogOfXPowerReduction.heads, Heads.erfi], fun E hE => rubi08_01Rule055XPowerTimesErfiOfLinearInLogOfXPowerReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E) (SignSymmetryLaws.real E)
    (ErfiHeadHasItsMeaning.real (by simp [rubi08_01Rule055XPowerTimesErfiOfLinearInLogOfXPowerReduction.heads]) hE)⟩

/-- RUBI 8.1 #56, in any interpretation with these laws. -/
theorem rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansion_holds_of_laws (K : PowerDerivativeLaws I P) {G : 𝕜 → 𝕜} (hE : ErfHeadHasItsMeaning I G) {ι : 𝕜}
    (hi : I.ext.head ⟨"nums1", "i"⟩ [] = ι) (hid : I.ext.headDefined ⟨"nums1", "i"⟩ [])
    (hsin : ∀ u, I.sin u = ι * 2⁻¹ * (I.exp (-(ι * u)) - I.exp (ι * u))) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansion.conditions rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansion.body rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansion.result rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansion.integrals := by
  intro env hcs t hF
  simp [rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansion, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hE.head, hE.dom, hi, hid, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  intro Φ H1 H2
  deriv_sum
  rw [hsin, show -(ι * (c + d * t ^ 2)) = -(ι * c) + -(ι * d * t ^ 2) by ring,
    show ι * (c + d * t ^ 2) = ι * c + ι * d * t ^ 2 by ring]
  ring

/-- RUBI 8.1 #56, over ℂ. -/
theorem rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansion.heads rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansion.heads, Heads.imaginaryUnit, Heads.erf], fun E hE => rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansion_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (ErfHeadHasItsMeaning.complex (by simp [rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansion.heads]) hE) (imaginaryUnit_complex (by simp [rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansion.heads]) hE).1 (imaginaryUnit_complex (by simp [rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansion.heads]) hE).2 complex_sin_exp⟩

/-- RUBI 8.1 #57, in any interpretation with these laws. -/
theorem rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansion_holds_of_laws (K : PowerDerivativeLaws I P) {G : 𝕜 → 𝕜} (hEc : ErfcHeadHasItsMeaning I G) {ι : 𝕜}
    (hi : I.ext.head ⟨"nums1", "i"⟩ [] = ι) (hid : I.ext.headDefined ⟨"nums1", "i"⟩ [])
    (hsin : ∀ u, I.sin u = ι * 2⁻¹ * (I.exp (-(ι * u)) - I.exp (ι * u))) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansion.conditions rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansion.body rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansion.result rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansion.integrals := by
  intro env hcs t hF
  simp [rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansion, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hEc.head, hEc.dom, hi, hid, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  intro Φ H1 H2
  deriv_sum
  rw [hsin, show -(ι * (c + d * t ^ 2)) = -(ι * c) + -(ι * d * t ^ 2) by ring,
    show ι * (c + d * t ^ 2) = ι * c + ι * d * t ^ 2 by ring]
  ring

/-- RUBI 8.1 #57, over ℂ. -/
theorem rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansion.heads rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansion.heads, Heads.imaginaryUnit, Heads.erfc], fun E hE => rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansion_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (ErfcHeadHasItsMeaning.complex (by simp [rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansion.heads]) hE) (imaginaryUnit_complex (by simp [rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansion.heads]) hE).1 (imaginaryUnit_complex (by simp [rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansion.heads]) hE).2 complex_sin_exp⟩

/-- RUBI 8.1 #58, in any interpretation with these laws. -/
theorem rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansion_holds_of_laws (K : PowerDerivativeLaws I P) {G : 𝕜 → 𝕜} (hEi : ErfiHeadHasItsMeaning I G) {ι : 𝕜}
    (hi : I.ext.head ⟨"nums1", "i"⟩ [] = ι) (hid : I.ext.headDefined ⟨"nums1", "i"⟩ [])
    (hsin : ∀ u, I.sin u = ι * 2⁻¹ * (I.exp (-(ι * u)) - I.exp (ι * u))) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansion.conditions rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansion.body rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansion.result rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansion.integrals := by
  intro env hcs t hF
  simp [rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansion, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hEi.head, hEi.dom, hi, hid, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  intro Φ H1 H2
  deriv_sum
  rw [hsin, show -(ι * (c + d * t ^ 2)) = -(ι * c) + -(ι * d * t ^ 2) by ring,
    show ι * (c + d * t ^ 2) = ι * c + ι * d * t ^ 2 by ring]
  ring

/-- RUBI 8.1 #58, over ℂ. -/
theorem rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansion.heads rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansion.heads, Heads.imaginaryUnit, Heads.erfi], fun E hE => rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansion_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (ErfiHeadHasItsMeaning.complex (by simp [rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansion.heads]) hE) (imaginaryUnit_complex (by simp [rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansion.heads]) hE).1 (imaginaryUnit_complex (by simp [rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansion.heads]) hE).2 complex_sin_exp⟩

/-- RUBI 8.1 #59, in any interpretation with these laws. -/
theorem rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansion_holds_of_laws (K : PowerDerivativeLaws I P) {G : 𝕜 → 𝕜} (hE : ErfHeadHasItsMeaning I G) {ι : 𝕜}
    (hi : I.ext.head ⟨"nums1", "i"⟩ [] = ι) (hid : I.ext.headDefined ⟨"nums1", "i"⟩ [])
    (hcos : ∀ u, I.cos u = 2⁻¹ * (I.exp (-(ι * u)) + I.exp (ι * u))) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansion.conditions rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansion.body rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansion.result rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansion.integrals := by
  intro env hcs t hF
  simp [rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansion, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hE.head, hE.dom, hi, hid, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  intro Φ H1 H2
  deriv_sum
  rw [hcos, show -(ι * (c + d * t ^ 2)) = -(ι * c) + -(ι * d * t ^ 2) by ring,
    show ι * (c + d * t ^ 2) = ι * c + ι * d * t ^ 2 by ring]
  ring

/-- RUBI 8.1 #59, over ℂ. -/
theorem rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansion.heads rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansion.heads, Heads.imaginaryUnit, Heads.erf], fun E hE => rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansion_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (ErfHeadHasItsMeaning.complex (by simp [rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansion.heads]) hE) (imaginaryUnit_complex (by simp [rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansion.heads]) hE).1 (imaginaryUnit_complex (by simp [rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansion.heads]) hE).2 complex_cos_exp⟩

/-- RUBI 8.1 #60, in any interpretation with these laws. -/
theorem rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansion_holds_of_laws (K : PowerDerivativeLaws I P) {G : 𝕜 → 𝕜} (hEc : ErfcHeadHasItsMeaning I G) {ι : 𝕜}
    (hi : I.ext.head ⟨"nums1", "i"⟩ [] = ι) (hid : I.ext.headDefined ⟨"nums1", "i"⟩ [])
    (hcos : ∀ u, I.cos u = 2⁻¹ * (I.exp (-(ι * u)) + I.exp (ι * u))) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansion.conditions rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansion.body rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansion.result rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansion.integrals := by
  intro env hcs t hF
  simp [rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansion, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hEc.head, hEc.dom, hi, hid, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  intro Φ H1 H2
  deriv_sum
  rw [hcos, show -(ι * (c + d * t ^ 2)) = -(ι * c) + -(ι * d * t ^ 2) by ring,
    show ι * (c + d * t ^ 2) = ι * c + ι * d * t ^ 2 by ring]
  ring

/-- RUBI 8.1 #60, over ℂ. -/
theorem rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansion.heads rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansion.heads, Heads.imaginaryUnit, Heads.erfc], fun E hE => rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansion_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (ErfcHeadHasItsMeaning.complex (by simp [rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansion.heads]) hE) (imaginaryUnit_complex (by simp [rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansion.heads]) hE).1 (imaginaryUnit_complex (by simp [rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansion.heads]) hE).2 complex_cos_exp⟩

/-- RUBI 8.1 #61, in any interpretation with these laws. -/
theorem rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansion_holds_of_laws (K : PowerDerivativeLaws I P) {G : 𝕜 → 𝕜} (hEi : ErfiHeadHasItsMeaning I G) {ι : 𝕜}
    (hi : I.ext.head ⟨"nums1", "i"⟩ [] = ι) (hid : I.ext.headDefined ⟨"nums1", "i"⟩ [])
    (hcos : ∀ u, I.cos u = 2⁻¹ * (I.exp (-(ι * u)) + I.exp (ι * u))) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansion.conditions rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansion.body rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansion.result rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansion.integrals := by
  intro env hcs t hF
  simp [rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansion, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hEi.head, hEi.dom, hi, hid, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  intro Φ H1 H2
  deriv_sum
  rw [hcos, show -(ι * (c + d * t ^ 2)) = -(ι * c) + -(ι * d * t ^ 2) by ring,
    show ι * (c + d * t ^ 2) = ι * c + ι * d * t ^ 2 by ring]
  ring

/-- RUBI 8.1 #61, over ℂ. -/
theorem rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansion.heads rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansion.heads, Heads.imaginaryUnit, Heads.erfi], fun E hE => rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansion_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (ErfiHeadHasItsMeaning.complex (by simp [rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansion.heads]) hE) (imaginaryUnit_complex (by simp [rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansion.heads]) hE).1 (imaginaryUnit_complex (by simp [rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansion.heads]) hE).2 complex_cos_exp⟩

/-- RUBI 8.1 #62, in any interpretation with these laws. -/
theorem rubi08_01Rule062SinhOfQuadraticBinomialTimesErfExpansion_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I) {G : 𝕜 → 𝕜} (hE : ErfHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule062SinhOfQuadraticBinomialTimesErfExpansion.conditions rubi08_01Rule062SinhOfQuadraticBinomialTimesErfExpansion.body rubi08_01Rule062SinhOfQuadraticBinomialTimesErfExpansion.result rubi08_01Rule062SinhOfQuadraticBinomialTimesErfExpansion.integrals := by
  intro env hcs t hF
  simp [rubi08_01Rule062SinhOfQuadraticBinomialTimesErfExpansion, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hE.head, hE.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, C.exp_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  intro Φ H1 H2
  deriv_sum
  rw [C.sinh_exp, ← C.exp_neg, show -(c + d * t ^ 2) = -c + -(d * t ^ 2) by ring]
  ring

/-- RUBI 8.1 #62, over ℝ. -/
theorem rubi08_01Rule062SinhOfQuadraticBinomialTimesErfExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule062SinhOfQuadraticBinomialTimesErfExpansion.heads rubi08_01Rule062SinhOfQuadraticBinomialTimesErfExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule062SinhOfQuadraticBinomialTimesErfExpansion.heads, Heads.erf], fun E hE => rubi08_01Rule062SinhOfQuadraticBinomialTimesErfExpansion_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)
    (ErfHeadHasItsMeaning.real (by simp [rubi08_01Rule062SinhOfQuadraticBinomialTimesErfExpansion.heads]) hE)⟩

/-- RUBI 8.1 #62, over ℂ. -/
theorem rubi08_01Rule062SinhOfQuadraticBinomialTimesErfExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule062SinhOfQuadraticBinomialTimesErfExpansion.heads rubi08_01Rule062SinhOfQuadraticBinomialTimesErfExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule062SinhOfQuadraticBinomialTimesErfExpansion.heads, Heads.erf], fun E hE => rubi08_01Rule062SinhOfQuadraticBinomialTimesErfExpansion_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)
    (ErfHeadHasItsMeaning.complex (by simp [rubi08_01Rule062SinhOfQuadraticBinomialTimesErfExpansion.heads]) hE)⟩

/-- RUBI 8.1 #63, in any interpretation with these laws. -/
theorem rubi08_01Rule063SinhOfQuadraticBinomialTimesErfcExpansion_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I) {G : 𝕜 → 𝕜} (hEc : ErfcHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule063SinhOfQuadraticBinomialTimesErfcExpansion.conditions rubi08_01Rule063SinhOfQuadraticBinomialTimesErfcExpansion.body rubi08_01Rule063SinhOfQuadraticBinomialTimesErfcExpansion.result rubi08_01Rule063SinhOfQuadraticBinomialTimesErfcExpansion.integrals := by
  intro env hcs t hF
  simp [rubi08_01Rule063SinhOfQuadraticBinomialTimesErfcExpansion, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hEc.head, hEc.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, C.exp_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  intro Φ H1 H2
  deriv_sum
  rw [C.sinh_exp, ← C.exp_neg, show -(c + d * t ^ 2) = -c + -(d * t ^ 2) by ring]
  ring

/-- RUBI 8.1 #63, over ℝ. -/
theorem rubi08_01Rule063SinhOfQuadraticBinomialTimesErfcExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule063SinhOfQuadraticBinomialTimesErfcExpansion.heads rubi08_01Rule063SinhOfQuadraticBinomialTimesErfcExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule063SinhOfQuadraticBinomialTimesErfcExpansion.heads, Heads.erfc], fun E hE => rubi08_01Rule063SinhOfQuadraticBinomialTimesErfcExpansion_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)
    (ErfcHeadHasItsMeaning.real (by simp [rubi08_01Rule063SinhOfQuadraticBinomialTimesErfcExpansion.heads]) hE)⟩

/-- RUBI 8.1 #63, over ℂ. -/
theorem rubi08_01Rule063SinhOfQuadraticBinomialTimesErfcExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule063SinhOfQuadraticBinomialTimesErfcExpansion.heads rubi08_01Rule063SinhOfQuadraticBinomialTimesErfcExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule063SinhOfQuadraticBinomialTimesErfcExpansion.heads, Heads.erfc], fun E hE => rubi08_01Rule063SinhOfQuadraticBinomialTimesErfcExpansion_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)
    (ErfcHeadHasItsMeaning.complex (by simp [rubi08_01Rule063SinhOfQuadraticBinomialTimesErfcExpansion.heads]) hE)⟩

/-- RUBI 8.1 #64, in any interpretation with these laws. -/
theorem rubi08_01Rule064SinhOfQuadraticBinomialTimesErfiExpansion_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I) {G : 𝕜 → 𝕜} (hEi : ErfiHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule064SinhOfQuadraticBinomialTimesErfiExpansion.conditions rubi08_01Rule064SinhOfQuadraticBinomialTimesErfiExpansion.body rubi08_01Rule064SinhOfQuadraticBinomialTimesErfiExpansion.result rubi08_01Rule064SinhOfQuadraticBinomialTimesErfiExpansion.integrals := by
  intro env hcs t hF
  simp [rubi08_01Rule064SinhOfQuadraticBinomialTimesErfiExpansion, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hEi.head, hEi.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, C.exp_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  intro Φ H1 H2
  deriv_sum
  rw [C.sinh_exp, ← C.exp_neg, show -(c + d * t ^ 2) = -c + -(d * t ^ 2) by ring]
  ring

/-- RUBI 8.1 #64, over ℝ. -/
theorem rubi08_01Rule064SinhOfQuadraticBinomialTimesErfiExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule064SinhOfQuadraticBinomialTimesErfiExpansion.heads rubi08_01Rule064SinhOfQuadraticBinomialTimesErfiExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule064SinhOfQuadraticBinomialTimesErfiExpansion.heads, Heads.erfi], fun E hE => rubi08_01Rule064SinhOfQuadraticBinomialTimesErfiExpansion_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)
    (ErfiHeadHasItsMeaning.real (by simp [rubi08_01Rule064SinhOfQuadraticBinomialTimesErfiExpansion.heads]) hE)⟩

/-- RUBI 8.1 #64, over ℂ. -/
theorem rubi08_01Rule064SinhOfQuadraticBinomialTimesErfiExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule064SinhOfQuadraticBinomialTimesErfiExpansion.heads rubi08_01Rule064SinhOfQuadraticBinomialTimesErfiExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule064SinhOfQuadraticBinomialTimesErfiExpansion.heads, Heads.erfi], fun E hE => rubi08_01Rule064SinhOfQuadraticBinomialTimesErfiExpansion_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)
    (ErfiHeadHasItsMeaning.complex (by simp [rubi08_01Rule064SinhOfQuadraticBinomialTimesErfiExpansion.heads]) hE)⟩

/-- RUBI 8.1 #65, in any interpretation with these laws. -/
theorem rubi08_01Rule065CoshOfQuadraticBinomialTimesErfExpansion_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I) {G : 𝕜 → 𝕜} (hE : ErfHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule065CoshOfQuadraticBinomialTimesErfExpansion.conditions rubi08_01Rule065CoshOfQuadraticBinomialTimesErfExpansion.body rubi08_01Rule065CoshOfQuadraticBinomialTimesErfExpansion.result rubi08_01Rule065CoshOfQuadraticBinomialTimesErfExpansion.integrals := by
  intro env hcs t hF
  simp [rubi08_01Rule065CoshOfQuadraticBinomialTimesErfExpansion, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hE.head, hE.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, C.exp_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  intro Φ H1 H2
  deriv_sum
  rw [C.cosh_exp, ← C.exp_neg, show -(c + d * t ^ 2) = -c + -(d * t ^ 2) by ring]
  ring

/-- RUBI 8.1 #65, over ℝ. -/
theorem rubi08_01Rule065CoshOfQuadraticBinomialTimesErfExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule065CoshOfQuadraticBinomialTimesErfExpansion.heads rubi08_01Rule065CoshOfQuadraticBinomialTimesErfExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule065CoshOfQuadraticBinomialTimesErfExpansion.heads, Heads.erf], fun E hE => rubi08_01Rule065CoshOfQuadraticBinomialTimesErfExpansion_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)
    (ErfHeadHasItsMeaning.real (by simp [rubi08_01Rule065CoshOfQuadraticBinomialTimesErfExpansion.heads]) hE)⟩

/-- RUBI 8.1 #65, over ℂ. -/
theorem rubi08_01Rule065CoshOfQuadraticBinomialTimesErfExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule065CoshOfQuadraticBinomialTimesErfExpansion.heads rubi08_01Rule065CoshOfQuadraticBinomialTimesErfExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule065CoshOfQuadraticBinomialTimesErfExpansion.heads, Heads.erf], fun E hE => rubi08_01Rule065CoshOfQuadraticBinomialTimesErfExpansion_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)
    (ErfHeadHasItsMeaning.complex (by simp [rubi08_01Rule065CoshOfQuadraticBinomialTimesErfExpansion.heads]) hE)⟩

/-- RUBI 8.1 #66, in any interpretation with these laws. -/
theorem rubi08_01Rule066CoshOfQuadraticBinomialTimesErfcExpansion_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I) {G : 𝕜 → 𝕜} (hEc : ErfcHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule066CoshOfQuadraticBinomialTimesErfcExpansion.conditions rubi08_01Rule066CoshOfQuadraticBinomialTimesErfcExpansion.body rubi08_01Rule066CoshOfQuadraticBinomialTimesErfcExpansion.result rubi08_01Rule066CoshOfQuadraticBinomialTimesErfcExpansion.integrals := by
  intro env hcs t hF
  simp [rubi08_01Rule066CoshOfQuadraticBinomialTimesErfcExpansion, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hEc.head, hEc.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, C.exp_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  intro Φ H1 H2
  deriv_sum
  rw [C.cosh_exp, ← C.exp_neg, show -(c + d * t ^ 2) = -c + -(d * t ^ 2) by ring]
  ring

/-- RUBI 8.1 #66, over ℝ. -/
theorem rubi08_01Rule066CoshOfQuadraticBinomialTimesErfcExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule066CoshOfQuadraticBinomialTimesErfcExpansion.heads rubi08_01Rule066CoshOfQuadraticBinomialTimesErfcExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule066CoshOfQuadraticBinomialTimesErfcExpansion.heads, Heads.erfc], fun E hE => rubi08_01Rule066CoshOfQuadraticBinomialTimesErfcExpansion_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)
    (ErfcHeadHasItsMeaning.real (by simp [rubi08_01Rule066CoshOfQuadraticBinomialTimesErfcExpansion.heads]) hE)⟩

/-- RUBI 8.1 #66, over ℂ. -/
theorem rubi08_01Rule066CoshOfQuadraticBinomialTimesErfcExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule066CoshOfQuadraticBinomialTimesErfcExpansion.heads rubi08_01Rule066CoshOfQuadraticBinomialTimesErfcExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule066CoshOfQuadraticBinomialTimesErfcExpansion.heads, Heads.erfc], fun E hE => rubi08_01Rule066CoshOfQuadraticBinomialTimesErfcExpansion_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)
    (ErfcHeadHasItsMeaning.complex (by simp [rubi08_01Rule066CoshOfQuadraticBinomialTimesErfcExpansion.heads]) hE)⟩

/-- RUBI 8.1 #67, in any interpretation with these laws. -/
theorem rubi08_01Rule067CoshOfQuadraticBinomialTimesErfiExpansion_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I) {G : 𝕜 → 𝕜} (hEi : ErfiHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule067CoshOfQuadraticBinomialTimesErfiExpansion.conditions rubi08_01Rule067CoshOfQuadraticBinomialTimesErfiExpansion.body rubi08_01Rule067CoshOfQuadraticBinomialTimesErfiExpansion.result rubi08_01Rule067CoshOfQuadraticBinomialTimesErfiExpansion.integrals := by
  intro env hcs t hF
  simp [rubi08_01Rule067CoshOfQuadraticBinomialTimesErfiExpansion, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hEi.head, hEi.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, C.exp_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  intro Φ H1 H2
  deriv_sum
  rw [C.cosh_exp, ← C.exp_neg, show -(c + d * t ^ 2) = -c + -(d * t ^ 2) by ring]
  ring

/-- RUBI 8.1 #67, over ℝ. -/
theorem rubi08_01Rule067CoshOfQuadraticBinomialTimesErfiExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule067CoshOfQuadraticBinomialTimesErfiExpansion.heads rubi08_01Rule067CoshOfQuadraticBinomialTimesErfiExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule067CoshOfQuadraticBinomialTimesErfiExpansion.heads, Heads.erfi], fun E hE => rubi08_01Rule067CoshOfQuadraticBinomialTimesErfiExpansion_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)
    (ErfiHeadHasItsMeaning.real (by simp [rubi08_01Rule067CoshOfQuadraticBinomialTimesErfiExpansion.heads]) hE)⟩

/-- RUBI 8.1 #67, over ℂ. -/
theorem rubi08_01Rule067CoshOfQuadraticBinomialTimesErfiExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule067CoshOfQuadraticBinomialTimesErfiExpansion.heads rubi08_01Rule067CoshOfQuadraticBinomialTimesErfiExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule067CoshOfQuadraticBinomialTimesErfiExpansion.heads, Heads.erfi], fun E hE => rubi08_01Rule067CoshOfQuadraticBinomialTimesErfiExpansion_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)
    (ErfiHeadHasItsMeaning.complex (by simp [rubi08_01Rule067CoshOfQuadraticBinomialTimesErfiExpansion.heads]) hE)⟩

end

/-! ### Off the branch cuts -/

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rubi08_01Rule049ErfOfLinearInLogOfXPowerReduction` over ℂ, off the branch cuts. -/
theorem rubi08_01Rule049ErfOfLinearInLogOfXPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule049ErfOfLinearInLogOfXPowerReduction.heads rubi08_01Rule049ErfOfLinearInLogOfXPowerReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi08_01Rule049ErfOfLinearInLogOfXPowerReduction.heads, Heads.erf])
    (fun E _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi08_01Rule049ErfOfLinearInLogOfXPowerReduction]) (by simp [rubi08_01Rule049ErfOfLinearInLogOfXPowerReduction])
      (by decide) (by decide))
    fun E hE => let L := InterpretationLaws.complex_away_from_log_cut E
      let S := SignSymmetryLaws.complex E
      let H := ErfHeadHasItsMeaning.complex (by simp [rubi08_01Rule049ErfOfLinearInLogOfXPowerReduction.heads]) hE
      rubi08_01Rule049ErfOfLinearInLogOfXPowerReduction_holds_of_laws L.pow L.fn (LogDerivativeLaws.complex_away_from_log_cut E) ⟨S.sin_neg, S.cos_neg, S.pi_ne, S.rootPi, S.rootPi_ne, S.rootPi_sq, S.lt_int⟩ ⟨H.head, H.dom, H.deriv⟩

/-- `rubi08_01Rule050ErfcOfLinearInLogOfXPowerReduction` over ℂ, off the branch cuts. -/
theorem rubi08_01Rule050ErfcOfLinearInLogOfXPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule050ErfcOfLinearInLogOfXPowerReduction.heads rubi08_01Rule050ErfcOfLinearInLogOfXPowerReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi08_01Rule050ErfcOfLinearInLogOfXPowerReduction.heads, Heads.erfc])
    (fun E _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi08_01Rule050ErfcOfLinearInLogOfXPowerReduction]) (by simp [rubi08_01Rule050ErfcOfLinearInLogOfXPowerReduction])
      (by decide) (by decide))
    fun E hE => let L := InterpretationLaws.complex_away_from_log_cut E
      let S := SignSymmetryLaws.complex E
      let H := ErfcHeadHasItsMeaning.complex (by simp [rubi08_01Rule050ErfcOfLinearInLogOfXPowerReduction.heads]) hE
      rubi08_01Rule050ErfcOfLinearInLogOfXPowerReduction_holds_of_laws L.pow L.fn (LogDerivativeLaws.complex_away_from_log_cut E) ⟨S.sin_neg, S.cos_neg, S.pi_ne, S.rootPi, S.rootPi_ne, S.rootPi_sq, S.lt_int⟩ ⟨H.head, H.dom, H.deriv⟩

/-- `rubi08_01Rule051ErfiOfLinearInLogOfXPowerReduction` over ℂ, off the branch cuts. -/
theorem rubi08_01Rule051ErfiOfLinearInLogOfXPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule051ErfiOfLinearInLogOfXPowerReduction.heads rubi08_01Rule051ErfiOfLinearInLogOfXPowerReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi08_01Rule051ErfiOfLinearInLogOfXPowerReduction.heads, Heads.erfi])
    (fun E _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi08_01Rule051ErfiOfLinearInLogOfXPowerReduction]) (by simp [rubi08_01Rule051ErfiOfLinearInLogOfXPowerReduction])
      (by decide) (by decide))
    fun E hE => let L := InterpretationLaws.complex_away_from_log_cut E
      let S := SignSymmetryLaws.complex E
      let H := ErfiHeadHasItsMeaning.complex (by simp [rubi08_01Rule051ErfiOfLinearInLogOfXPowerReduction.heads]) hE
      rubi08_01Rule051ErfiOfLinearInLogOfXPowerReduction_holds_of_laws L.pow (LogDerivativeLaws.complex_away_from_log_cut E) ⟨S.sin_neg, S.cos_neg, S.pi_ne, S.rootPi, S.rootPi_ne, S.rootPi_sq, S.lt_int⟩ ⟨H.head, H.dom, H.deriv⟩

/-- `rubi08_01Rule053XPowerTimesErfOfLinearInLogOfXPowerReduction` over ℂ, off the branch cuts. -/
theorem rubi08_01Rule053XPowerTimesErfOfLinearInLogOfXPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule053XPowerTimesErfOfLinearInLogOfXPowerReduction.heads rubi08_01Rule053XPowerTimesErfOfLinearInLogOfXPowerReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi08_01Rule053XPowerTimesErfOfLinearInLogOfXPowerReduction.heads, Heads.erf])
    (fun E _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi08_01Rule053XPowerTimesErfOfLinearInLogOfXPowerReduction]) (by simp [rubi08_01Rule053XPowerTimesErfOfLinearInLogOfXPowerReduction])
      (by decide) (by decide))
    fun E hE => let L := InterpretationLaws.complex_away_from_log_cut E
      let S := SignSymmetryLaws.complex E
      let H := ErfHeadHasItsMeaning.complex (by simp [rubi08_01Rule053XPowerTimesErfOfLinearInLogOfXPowerReduction.heads]) hE
      rubi08_01Rule053XPowerTimesErfOfLinearInLogOfXPowerReduction_holds_of_laws L.pow L.fn (LogDerivativeLaws.complex_away_from_log_cut E) ⟨S.sin_neg, S.cos_neg, S.pi_ne, S.rootPi, S.rootPi_ne, S.rootPi_sq, S.lt_int⟩ ⟨H.head, H.dom, H.deriv⟩

/-- `rubi08_01Rule054XPowerTimesErfcOfLinearInLogOfXPowerReduction` over ℂ, off the branch cuts. -/
theorem rubi08_01Rule054XPowerTimesErfcOfLinearInLogOfXPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule054XPowerTimesErfcOfLinearInLogOfXPowerReduction.heads rubi08_01Rule054XPowerTimesErfcOfLinearInLogOfXPowerReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi08_01Rule054XPowerTimesErfcOfLinearInLogOfXPowerReduction.heads, Heads.erfc])
    (fun E _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi08_01Rule054XPowerTimesErfcOfLinearInLogOfXPowerReduction]) (by simp [rubi08_01Rule054XPowerTimesErfcOfLinearInLogOfXPowerReduction])
      (by decide) (by decide))
    fun E hE => let L := InterpretationLaws.complex_away_from_log_cut E
      let S := SignSymmetryLaws.complex E
      let H := ErfcHeadHasItsMeaning.complex (by simp [rubi08_01Rule054XPowerTimesErfcOfLinearInLogOfXPowerReduction.heads]) hE
      rubi08_01Rule054XPowerTimesErfcOfLinearInLogOfXPowerReduction_holds_of_laws L.pow L.fn (LogDerivativeLaws.complex_away_from_log_cut E) ⟨S.sin_neg, S.cos_neg, S.pi_ne, S.rootPi, S.rootPi_ne, S.rootPi_sq, S.lt_int⟩ ⟨H.head, H.dom, H.deriv⟩

/-- `rubi08_01Rule055XPowerTimesErfiOfLinearInLogOfXPowerReduction` over ℂ, off the branch cuts. -/
theorem rubi08_01Rule055XPowerTimesErfiOfLinearInLogOfXPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule055XPowerTimesErfiOfLinearInLogOfXPowerReduction.heads rubi08_01Rule055XPowerTimesErfiOfLinearInLogOfXPowerReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi08_01Rule055XPowerTimesErfiOfLinearInLogOfXPowerReduction.heads, Heads.erfi])
    (fun E _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi08_01Rule055XPowerTimesErfiOfLinearInLogOfXPowerReduction]) (by simp [rubi08_01Rule055XPowerTimesErfiOfLinearInLogOfXPowerReduction])
      (by decide) (by decide))
    fun E hE => let L := InterpretationLaws.complex_away_from_log_cut E
      let S := SignSymmetryLaws.complex E
      let H := ErfiHeadHasItsMeaning.complex (by simp [rubi08_01Rule055XPowerTimesErfiOfLinearInLogOfXPowerReduction.heads]) hE
      rubi08_01Rule055XPowerTimesErfiOfLinearInLogOfXPowerReduction_holds_of_laws L.pow (LogDerivativeLaws.complex_away_from_log_cut E) ⟨S.sin_neg, S.cos_neg, S.pi_ne, S.rootPi, S.rootPi_ne, S.rootPi_sq, S.lt_int⟩ ⟨H.head, H.dom, H.deriv⟩

end

end OSR.Rubi
