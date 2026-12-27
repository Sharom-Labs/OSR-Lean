module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_01.StatedRules001To024OfPowersOfErfErfcAndErfi
public import OSR.Toolkit.ErrorIntegrals
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 8.1: proofs (core v2 layout, docs/core-v2.md)

`Erf`, `Erfc`, and `Erfi` of `a + b x`: the functions themselves, their squares, and the products
with a
power of `x`.  The proofs hold in any interpretation with the laws of the elementary functions; the
statements over ℝ and over ℂ are instances. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

omit [CharZero 𝕜] in
/-- RUBI 8.1 #1, in any interpretation with these laws. -/
theorem rubi08_01Rule001ErfClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hE : ErfHeadHasItsMeaning I G) :
    AntiderivativeHoldsForAllExponents I P "x" rubi08_01Rule001ErfClosedForm.conditions rubi08_01Rule001ErfClosedForm.body rubi08_01Rule001ErfClosedForm.result := by
  intro env hcs t hF
  simp [rubi08_01Rule001ErfClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hE.head, hE.dom, K.pow_neg_one, K.pow_two, S.rootPi, S.rootPi_ne, C.exp_ne]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  have hb : b ≠ 0 := ‹_›
  have hu := hasDerivAt_const_add_const_mul (a := a) (b := b) (t := t)
  have hg := hE.comp hu
  have he := exp_inv_comp C (hu.fun_pow 2)
  refine ⟨by from_hyps, ?_⟩
  deriv_sum
  have h2 := S.rootPi_ne
  have h3 := C.exp_ne ((a + b * t) ^ 2)
  field_simp
  ring

/-- RUBI 8.1 #1, over ℝ. -/
theorem rubi08_01Rule001ErfClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule001ErfClosedForm.heads rubi08_01Rule001ErfClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule001ErfClosedForm.heads, Heads.erf], fun E hE => rubi08_01Rule001ErfClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
      (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (ErfHeadHasItsMeaning.real (by simp [rubi08_01Rule001ErfClosedForm.heads]) hE)⟩

/-- RUBI 8.1 #1, over ℂ. -/
theorem rubi08_01Rule001ErfClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule001ErfClosedForm.heads rubi08_01Rule001ErfClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule001ErfClosedForm.heads, Heads.erf], fun E hE => rubi08_01Rule001ErfClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
      (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (ErfHeadHasItsMeaning.complex (by simp [rubi08_01Rule001ErfClosedForm.heads]) hE)⟩

omit [CharZero 𝕜] in
/-- RUBI 8.1 #2, in any interpretation with these laws. -/
theorem rubi08_01Rule002ErfcClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hEc : ErfcHeadHasItsMeaning I G) :
    AntiderivativeHoldsForAllExponents I P "x" rubi08_01Rule002ErfcClosedForm.conditions rubi08_01Rule002ErfcClosedForm.body rubi08_01Rule002ErfcClosedForm.result := by
  intro env hcs t hF
  simp [rubi08_01Rule002ErfcClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hEc.head, hEc.dom, K.pow_neg_one, K.pow_two, S.rootPi, S.rootPi_ne, C.exp_ne]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  have hb : b ≠ 0 := ‹_›
  have hu := hasDerivAt_const_add_const_mul (a := a) (b := b) (t := t)
  have hg := hEc.comp hu
  have he := exp_inv_comp C (hu.fun_pow 2)
  refine ⟨by from_hyps, ?_⟩
  deriv_sum
  have h2 := S.rootPi_ne
  have h3 := C.exp_ne ((a + b * t) ^ 2)
  field_simp
  ring

/-- RUBI 8.1 #2, over ℝ. -/
theorem rubi08_01Rule002ErfcClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule002ErfcClosedForm.heads rubi08_01Rule002ErfcClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule002ErfcClosedForm.heads, Heads.erfc], fun E hE => rubi08_01Rule002ErfcClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
      (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (ErfcHeadHasItsMeaning.real (by simp [rubi08_01Rule002ErfcClosedForm.heads]) hE)⟩

/-- RUBI 8.1 #2, over ℂ. -/
theorem rubi08_01Rule002ErfcClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule002ErfcClosedForm.heads rubi08_01Rule002ErfcClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule002ErfcClosedForm.heads, Heads.erfc], fun E hE => rubi08_01Rule002ErfcClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
      (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (ErfcHeadHasItsMeaning.complex (by simp [rubi08_01Rule002ErfcClosedForm.heads]) hE)⟩

omit [CharZero 𝕜] in
/-- RUBI 8.1 #3, in any interpretation with these laws. -/
theorem rubi08_01Rule003ErfiClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hEi : ErfiHeadHasItsMeaning I G) :
    AntiderivativeHoldsForAllExponents I P "x" rubi08_01Rule003ErfiClosedForm.conditions rubi08_01Rule003ErfiClosedForm.body rubi08_01Rule003ErfiClosedForm.result := by
  intro env hcs t hF
  simp [rubi08_01Rule003ErfiClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hEi.head, hEi.dom, K.pow_neg_one, K.pow_two, S.rootPi, S.rootPi_ne]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  have hb : b ≠ 0 := ‹_›
  have hu := hasDerivAt_const_add_const_mul (a := a) (b := b) (t := t)
  have hg := hEi.comp hu
  have he := exp_comp C (hu.fun_pow 2)
  refine ⟨by from_hyps, ?_⟩
  deriv_sum
  have h2 := S.rootPi_ne
  field_simp
  ring

/-- RUBI 8.1 #3, over ℝ. -/
theorem rubi08_01Rule003ErfiClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule003ErfiClosedForm.heads rubi08_01Rule003ErfiClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule003ErfiClosedForm.heads, Heads.erfi], fun E hE => rubi08_01Rule003ErfiClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
      (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (ErfiHeadHasItsMeaning.real (by simp [rubi08_01Rule003ErfiClosedForm.heads]) hE)⟩

/-- RUBI 8.1 #3, over ℂ. -/
theorem rubi08_01Rule003ErfiClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule003ErfiClosedForm.heads rubi08_01Rule003ErfiClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule003ErfiClosedForm.heads, Heads.erfi], fun E hE => rubi08_01Rule003ErfiClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
      (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (ErfiHeadHasItsMeaning.complex (by simp [rubi08_01Rule003ErfiClosedForm.heads]) hE)⟩

/-- RUBI 8.1 #4, in any interpretation with these laws. -/
theorem rubi08_01Rule004ErfSquaredReduction_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hE : ErfHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule004ErfSquaredReduction.conditions rubi08_01Rule004ErfSquaredReduction.body rubi08_01Rule004ErfSquaredReduction.result rubi08_01Rule004ErfSquaredReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_01Rule004ErfSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hE.head, hE.dom,
      K.pow_neg_one, K.pow_two, S.rootPi, S.rootPi_ne, C.exp_ne]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  have hb : b ≠ 0 := ‹_›
  have hu := hasDerivAt_const_add_const_mul (a := a) (b := b) (t := t)
  have hg := hE.comp hu
  intro Φ H1
  refine ⟨by from_hyps, ?_⟩
  deriv_sum
  have h2 := S.rootPi_ne
  field_simp
  ring

/-- RUBI 8.1 #4, over ℝ. -/
theorem rubi08_01Rule004ErfSquaredReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule004ErfSquaredReduction.heads rubi08_01Rule004ErfSquaredReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule004ErfSquaredReduction.heads, Heads.erf], fun E hE => rubi08_01Rule004ErfSquaredReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
      (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (ErfHeadHasItsMeaning.real (by simp [rubi08_01Rule004ErfSquaredReduction.heads]) hE)⟩

/-- RUBI 8.1 #4, over ℂ. -/
theorem rubi08_01Rule004ErfSquaredReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule004ErfSquaredReduction.heads rubi08_01Rule004ErfSquaredReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule004ErfSquaredReduction.heads, Heads.erf], fun E hE => rubi08_01Rule004ErfSquaredReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
      (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (ErfHeadHasItsMeaning.complex (by simp [rubi08_01Rule004ErfSquaredReduction.heads]) hE)⟩

/-- RUBI 8.1 #5, in any interpretation with these laws. -/
theorem rubi08_01Rule005ErfcSquaredReduction_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hEc : ErfcHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule005ErfcSquaredReduction.conditions rubi08_01Rule005ErfcSquaredReduction.body rubi08_01Rule005ErfcSquaredReduction.result rubi08_01Rule005ErfcSquaredReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_01Rule005ErfcSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hEc.head, hEc.dom,
      K.pow_neg_one, K.pow_two, S.rootPi, S.rootPi_ne, C.exp_ne]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  have hb : b ≠ 0 := ‹_›
  have hu := hasDerivAt_const_add_const_mul (a := a) (b := b) (t := t)
  have hg := hEc.comp hu
  intro Φ H1
  refine ⟨by from_hyps, ?_⟩
  deriv_sum
  have h2 := S.rootPi_ne
  field_simp
  ring

/-- RUBI 8.1 #5, over ℝ. -/
theorem rubi08_01Rule005ErfcSquaredReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule005ErfcSquaredReduction.heads rubi08_01Rule005ErfcSquaredReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule005ErfcSquaredReduction.heads, Heads.erfc], fun E hE => rubi08_01Rule005ErfcSquaredReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
      (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (ErfcHeadHasItsMeaning.real (by simp [rubi08_01Rule005ErfcSquaredReduction.heads]) hE)⟩

/-- RUBI 8.1 #5, over ℂ. -/
theorem rubi08_01Rule005ErfcSquaredReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule005ErfcSquaredReduction.heads rubi08_01Rule005ErfcSquaredReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule005ErfcSquaredReduction.heads, Heads.erfc], fun E hE => rubi08_01Rule005ErfcSquaredReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
      (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (ErfcHeadHasItsMeaning.complex (by simp [rubi08_01Rule005ErfcSquaredReduction.heads]) hE)⟩

omit [CharZero 𝕜] in
/-- RUBI 8.1 #6, in any interpretation with these laws. -/
theorem rubi08_01Rule006ErfiSquaredReduction_holds_of_laws (K : PowerDerivativeLaws I P)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hEi : ErfiHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule006ErfiSquaredReduction.conditions rubi08_01Rule006ErfiSquaredReduction.body rubi08_01Rule006ErfiSquaredReduction.result rubi08_01Rule006ErfiSquaredReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_01Rule006ErfiSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hEi.head, hEi.dom,
      K.pow_neg_one, K.pow_two, S.rootPi, S.rootPi_ne]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  have hb : b ≠ 0 := ‹_›
  have hu := hasDerivAt_const_add_const_mul (a := a) (b := b) (t := t)
  have hg := hEi.comp hu
  intro Φ H1
  refine ⟨by from_hyps, ?_⟩
  deriv_sum
  have h2 := S.rootPi_ne
  field_simp
  ring

/-- RUBI 8.1 #6, over ℝ. -/
theorem rubi08_01Rule006ErfiSquaredReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule006ErfiSquaredReduction.heads rubi08_01Rule006ErfiSquaredReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule006ErfiSquaredReduction.heads, Heads.erfi], fun E hE => rubi08_01Rule006ErfiSquaredReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
      (SignSymmetryLaws.real E)
    (ErfiHeadHasItsMeaning.real (by simp [rubi08_01Rule006ErfiSquaredReduction.heads]) hE)⟩

/-- RUBI 8.1 #6, over ℂ. -/
theorem rubi08_01Rule006ErfiSquaredReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule006ErfiSquaredReduction.heads rubi08_01Rule006ErfiSquaredReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule006ErfiSquaredReduction.heads, Heads.erfi], fun E hE => rubi08_01Rule006ErfiSquaredReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
      (SignSymmetryLaws.complex E)
    (ErfiHeadHasItsMeaning.complex (by simp [rubi08_01Rule006ErfiSquaredReduction.heads]) hE)⟩

/-- RUBI 8.1 #13, in any interpretation with these laws. -/
theorem rubi08_01Rule013LinearPowerTimesErfReduction_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hE : ErfHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule013LinearPowerTimesErfReduction.conditions rubi08_01Rule013LinearPowerTimesErfReduction.body rubi08_01Rule013LinearPowerTimesErfReduction.result rubi08_01Rule013LinearPowerTimesErfReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_01Rule013LinearPowerTimesErfReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hE.head, hE.dom,
      I.toInt?_eq,
    K.pow_neg_one, K.pow_two, S.rootPi, S.rootPi_ne, C.exp_ne]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  have hm : m + 1 ≠ 0 := fun e => ‹¬m = -1› (eq_neg_of_add_eq_zero_left e)
  have h1 := eventually_pow_defined_of_int_shift K 1 hF (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_affine_pow_sub_one h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have hg := hE.comp (hasDerivAt_const_add_const_mul (a := a) (b := b) (t := t))
  refine ⟨h1, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  have h2 := S.rootPi_ne
  field_simp
  ring

/-- RUBI 8.1 #13, over ℝ. -/
theorem rubi08_01Rule013LinearPowerTimesErfReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule013LinearPowerTimesErfReduction.heads rubi08_01Rule013LinearPowerTimesErfReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule013LinearPowerTimesErfReduction.heads, Heads.erf], fun E hE => rubi08_01Rule013LinearPowerTimesErfReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
      (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (ErfHeadHasItsMeaning.real (by simp [rubi08_01Rule013LinearPowerTimesErfReduction.heads]) hE)⟩

/-- RUBI 8.1 #13, over ℂ. -/
theorem rubi08_01Rule013LinearPowerTimesErfReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule013LinearPowerTimesErfReduction.heads rubi08_01Rule013LinearPowerTimesErfReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule013LinearPowerTimesErfReduction.heads, Heads.erf], fun E hE => rubi08_01Rule013LinearPowerTimesErfReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
      (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (ErfHeadHasItsMeaning.complex (by simp [rubi08_01Rule013LinearPowerTimesErfReduction.heads]) hE)⟩

/-- RUBI 8.1 #14, in any interpretation with these laws. -/
theorem rubi08_01Rule014LinearPowerTimesErfcReduction_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hEc : ErfcHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule014LinearPowerTimesErfcReduction.conditions rubi08_01Rule014LinearPowerTimesErfcReduction.body rubi08_01Rule014LinearPowerTimesErfcReduction.result rubi08_01Rule014LinearPowerTimesErfcReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_01Rule014LinearPowerTimesErfcReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hEc.head, hEc.dom,
      I.toInt?_eq,
    K.pow_neg_one, K.pow_two, S.rootPi, S.rootPi_ne, C.exp_ne]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  have hm : m + 1 ≠ 0 := fun e => ‹¬m = -1› (eq_neg_of_add_eq_zero_left e)
  have h1 := eventually_pow_defined_of_int_shift K 1 hF (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_affine_pow_sub_one h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have hg := hEc.comp (hasDerivAt_const_add_const_mul (a := a) (b := b) (t := t))
  refine ⟨h1, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  have h2 := S.rootPi_ne
  field_simp
  ring

/-- RUBI 8.1 #14, over ℝ. -/
theorem rubi08_01Rule014LinearPowerTimesErfcReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule014LinearPowerTimesErfcReduction.heads rubi08_01Rule014LinearPowerTimesErfcReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule014LinearPowerTimesErfcReduction.heads, Heads.erfc], fun E hE => rubi08_01Rule014LinearPowerTimesErfcReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
      (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (ErfcHeadHasItsMeaning.real (by simp [rubi08_01Rule014LinearPowerTimesErfcReduction.heads]) hE)⟩

/-- RUBI 8.1 #14, over ℂ. -/
theorem rubi08_01Rule014LinearPowerTimesErfcReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule014LinearPowerTimesErfcReduction.heads rubi08_01Rule014LinearPowerTimesErfcReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule014LinearPowerTimesErfcReduction.heads, Heads.erfc], fun E hE => rubi08_01Rule014LinearPowerTimesErfcReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads
      E) (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (ErfcHeadHasItsMeaning.complex (by simp [rubi08_01Rule014LinearPowerTimesErfcReduction.heads]) hE)⟩

omit [CharZero 𝕜] in
/-- RUBI 8.1 #15, in any interpretation with these laws. -/
theorem rubi08_01Rule015LinearPowerTimesErfiReduction_holds_of_laws (K : PowerDerivativeLaws I P)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hEi : ErfiHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule015LinearPowerTimesErfiReduction.conditions rubi08_01Rule015LinearPowerTimesErfiReduction.body rubi08_01Rule015LinearPowerTimesErfiReduction.result rubi08_01Rule015LinearPowerTimesErfiReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_01Rule015LinearPowerTimesErfiReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hEi.head, hEi.dom,
      I.toInt?_eq,
    K.pow_neg_one, K.pow_two, S.rootPi, S.rootPi_ne]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  have hm : m + 1 ≠ 0 := fun e => ‹¬m = -1› (eq_neg_of_add_eq_zero_left e)
  have h1 := eventually_pow_defined_of_int_shift K 1 hF (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_affine_pow_sub_one h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have hg := hEi.comp (hasDerivAt_const_add_const_mul (a := a) (b := b) (t := t))
  refine ⟨h1, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  have h2 := S.rootPi_ne
  field_simp
  ring

/-- RUBI 8.1 #15, over ℝ. -/
theorem rubi08_01Rule015LinearPowerTimesErfiReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule015LinearPowerTimesErfiReduction.heads rubi08_01Rule015LinearPowerTimesErfiReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule015LinearPowerTimesErfiReduction.heads, Heads.erfi], fun E hE => rubi08_01Rule015LinearPowerTimesErfiReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
      (SignSymmetryLaws.real E)
    (ErfiHeadHasItsMeaning.real (by simp [rubi08_01Rule015LinearPowerTimesErfiReduction.heads]) hE)⟩

/-- RUBI 8.1 #15, over ℂ. -/
theorem rubi08_01Rule015LinearPowerTimesErfiReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule015LinearPowerTimesErfiReduction.heads rubi08_01Rule015LinearPowerTimesErfiReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule015LinearPowerTimesErfiReduction.heads, Heads.erfi], fun E hE => rubi08_01Rule015LinearPowerTimesErfiReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads
      E) (SignSymmetryLaws.complex E)
    (ErfiHeadHasItsMeaning.complex (by simp [rubi08_01Rule015LinearPowerTimesErfiReduction.heads]) hE)⟩

/-- RUBI 8.1 #16, in any interpretation with these laws. -/
theorem rubi08_01Rule016XPowerTimesErfSquaredReduction_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hE : ErfHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule016XPowerTimesErfSquaredReduction.conditions rubi08_01Rule016XPowerTimesErfSquaredReduction.body rubi08_01Rule016XPowerTimesErfSquaredReduction.result rubi08_01Rule016XPowerTimesErfSquaredReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_01Rule016XPowerTimesErfSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hE.head, hE.dom,
      I.toInt?_eq,
    K.pow_neg_one, K.pow_two, S.rootPi, S.rootPi_ne]
    at hcs hF ⊢
  generalize env "m" = m, env "b" = b at *
  casesm* _ ∧ _
  have hm : m + 1 ≠ 0 := S.add_one_ne_zero_of_pos_or_half_neg ‹I.lt 0 m ∨ I.lt _ 0›
  have h1 := eventually_pow_defined_of_int_shift K 1 hF (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_pow_sub_one h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have hg := hE.comp (hasDerivAt_const_mul_self (b := b) (t := t))
  beta_reduce at hg
  rw [← C.exp_neg, show -(b * t) ^ 2 = -(b ^ 2 * t ^ 2) by ring] at hg
  refine ⟨h1, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  have h2 := S.rootPi_ne
  field_simp
  ring

/-- RUBI 8.1 #16, over ℝ. -/
theorem rubi08_01Rule016XPowerTimesErfSquaredReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule016XPowerTimesErfSquaredReduction.heads rubi08_01Rule016XPowerTimesErfSquaredReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule016XPowerTimesErfSquaredReduction.heads, Heads.erf], fun E hE => rubi08_01Rule016XPowerTimesErfSquaredReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
      (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (ErfHeadHasItsMeaning.real (by simp [rubi08_01Rule016XPowerTimesErfSquaredReduction.heads]) hE)⟩

/-- RUBI 8.1 #16, over ℂ. -/
theorem rubi08_01Rule016XPowerTimesErfSquaredReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule016XPowerTimesErfSquaredReduction.heads rubi08_01Rule016XPowerTimesErfSquaredReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule016XPowerTimesErfSquaredReduction.heads, Heads.erf], fun E hE => rubi08_01Rule016XPowerTimesErfSquaredReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
      (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (ErfHeadHasItsMeaning.complex (by simp [rubi08_01Rule016XPowerTimesErfSquaredReduction.heads]) hE)⟩

/-- RUBI 8.1 #17, in any interpretation with these laws. -/
theorem rubi08_01Rule017XPowerTimesErfcSquaredReduction_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hEc : ErfcHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule017XPowerTimesErfcSquaredReduction.conditions rubi08_01Rule017XPowerTimesErfcSquaredReduction.body rubi08_01Rule017XPowerTimesErfcSquaredReduction.result rubi08_01Rule017XPowerTimesErfcSquaredReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_01Rule017XPowerTimesErfcSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hEc.head, hEc.dom,
      I.toInt?_eq,
    K.pow_neg_one, K.pow_two, S.rootPi, S.rootPi_ne]
    at hcs hF ⊢
  generalize env "m" = m, env "b" = b at *
  casesm* _ ∧ _
  have hm : m + 1 ≠ 0 := S.add_one_ne_zero_of_pos_or_half_neg ‹I.lt 0 m ∨ I.lt _ 0›
  have h1 := eventually_pow_defined_of_int_shift K 1 hF (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_pow_sub_one h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have hg := hEc.comp (hasDerivAt_const_mul_self (b := b) (t := t))
  beta_reduce at hg
  rw [← C.exp_neg, show -(b * t) ^ 2 = -(b ^ 2 * t ^ 2) by ring] at hg
  refine ⟨h1, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  have h2 := S.rootPi_ne
  field_simp
  ring

/-- RUBI 8.1 #17, over ℝ. -/
theorem rubi08_01Rule017XPowerTimesErfcSquaredReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule017XPowerTimesErfcSquaredReduction.heads rubi08_01Rule017XPowerTimesErfcSquaredReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule017XPowerTimesErfcSquaredReduction.heads, Heads.erfc], fun E hE => rubi08_01Rule017XPowerTimesErfcSquaredReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
      (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (ErfcHeadHasItsMeaning.real (by simp [rubi08_01Rule017XPowerTimesErfcSquaredReduction.heads]) hE)⟩

/-- RUBI 8.1 #17, over ℂ. -/
theorem rubi08_01Rule017XPowerTimesErfcSquaredReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule017XPowerTimesErfcSquaredReduction.heads rubi08_01Rule017XPowerTimesErfcSquaredReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule017XPowerTimesErfcSquaredReduction.heads, Heads.erfc], fun E hE => rubi08_01Rule017XPowerTimesErfcSquaredReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads
      E) (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (ErfcHeadHasItsMeaning.complex (by simp [rubi08_01Rule017XPowerTimesErfcSquaredReduction.heads]) hE)⟩

/-- RUBI 8.1 #18, in any interpretation with these laws. -/
theorem rubi08_01Rule018XPowerTimesErfiSquaredReduction_holds_of_laws (K : PowerDerivativeLaws I P)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hEi : ErfiHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule018XPowerTimesErfiSquaredReduction.conditions rubi08_01Rule018XPowerTimesErfiSquaredReduction.body rubi08_01Rule018XPowerTimesErfiSquaredReduction.result rubi08_01Rule018XPowerTimesErfiSquaredReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_01Rule018XPowerTimesErfiSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hEi.head, hEi.dom,
      I.toInt?_eq,
    K.pow_neg_one, K.pow_two, S.rootPi, S.rootPi_ne]
    at hcs hF ⊢
  generalize env "m" = m, env "b" = b at *
  casesm* _ ∧ _
  have hm : m + 1 ≠ 0 := S.add_one_ne_zero_of_pos_or_half_neg ‹I.lt 0 m ∨ I.lt _ 0›
  have h1 := eventually_pow_defined_of_int_shift K 1 hF (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_pow_sub_one h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have hg := hEi.comp (hasDerivAt_const_mul_self (b := b) (t := t))
  beta_reduce at hg
  rw [show (b * t) ^ 2 = b ^ 2 * t ^ 2 by ring] at hg
  refine ⟨h1, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  have h2 := S.rootPi_ne
  field_simp
  ring

/-- RUBI 8.1 #18, over ℝ. -/
theorem rubi08_01Rule018XPowerTimesErfiSquaredReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule018XPowerTimesErfiSquaredReduction.heads rubi08_01Rule018XPowerTimesErfiSquaredReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule018XPowerTimesErfiSquaredReduction.heads, Heads.erfi], fun E hE => rubi08_01Rule018XPowerTimesErfiSquaredReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
      (SignSymmetryLaws.real E)
    (ErfiHeadHasItsMeaning.real (by simp [rubi08_01Rule018XPowerTimesErfiSquaredReduction.heads]) hE)⟩

/-- RUBI 8.1 #18, over ℂ. -/
theorem rubi08_01Rule018XPowerTimesErfiSquaredReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule018XPowerTimesErfiSquaredReduction.heads rubi08_01Rule018XPowerTimesErfiSquaredReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule018XPowerTimesErfiSquaredReduction.heads, Heads.erfi], fun E hE => rubi08_01Rule018XPowerTimesErfiSquaredReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads
      E) (SignSymmetryLaws.complex E)
    (ErfiHeadHasItsMeaning.complex (by simp [rubi08_01Rule018XPowerTimesErfiSquaredReduction.heads]) hE)⟩

omit [CharZero 𝕜] in
/-- RUBI 8.1 #19, in any interpretation with these laws. -/
theorem rubi08_01Rule019LinearPowerTimesErfSquaredSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) {G : 𝕜 → 𝕜} (hE : ErfHeadHasItsMeaning I G) :
    SubstitutionHoldsForAllExponents I P "x" rubi08_01Rule019LinearPowerTimesErfSquaredSubstitution.conditions rubi08_01Rule019LinearPowerTimesErfSquaredSubstitution.body rubi08_01Rule019LinearPowerTimesErfSquaredSubstitution.result rubi08_01Rule019LinearPowerTimesErfSquaredSubstitution.integrals
        rubi08_01Rule019LinearPowerTimesErfSquaredSubstitution.substs := by
  intro env hcs t hF
  simp [rubi08_01Rule019LinearPowerTimesErfSquaredSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, hE.head,
      hE.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  obtain ⟨n, rfl⟩ := ‹∃ n : ℤ, m = n›
  have hb : b ≠ 0 := ‹_›
  have hx := K.ne_zero _ _ hF.self_of_nhds
  have e : b * c + -(a * d) + d * (a + b * t) = b * (c + d * t) := by ring
  have e1 : ((n : 𝕜) + 1) = ((n + 1 : ℤ) : 𝕜) := by push_cast; rfl
  refine ⟨K.defined_affine_nhds (K.int_defined _ _ (e ▸ mul_ne_zero hb hx)), fun Φ H1 =>
    ⟨⟨e1 ▸ K.int_defined _ _ hb, .inl ?_⟩, ?_⟩⟩
  · rw [e1, K.pow_int]; exact zpow_ne_zero _ hb
  have H := (H1.comp t hasDerivAt_const_add_const_mul).const_mul (P.pow b (n + 1))⁻¹
  refine H.congr_deriv ?_
  rw [e, e1, K.pow_int, K.pow_int, K.pow_int, mul_zpow, zpow_add_one₀ hb]
  have h3 := zpow_ne_zero n hb
  field_simp

/-- RUBI 8.1 #19, over ℝ. -/
theorem rubi08_01Rule019LinearPowerTimesErfSquaredSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule019LinearPowerTimesErfSquaredSubstitution.heads rubi08_01Rule019LinearPowerTimesErfSquaredSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule019LinearPowerTimesErfSquaredSubstitution.heads, Heads.erf], fun E hE => rubi08_01Rule019LinearPowerTimesErfSquaredSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (ErfHeadHasItsMeaning.real (by simp [rubi08_01Rule019LinearPowerTimesErfSquaredSubstitution.heads]) hE)⟩

/-- RUBI 8.1 #19, over ℂ. -/
theorem rubi08_01Rule019LinearPowerTimesErfSquaredSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule019LinearPowerTimesErfSquaredSubstitution.heads rubi08_01Rule019LinearPowerTimesErfSquaredSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule019LinearPowerTimesErfSquaredSubstitution.heads, Heads.erf], fun E hE => rubi08_01Rule019LinearPowerTimesErfSquaredSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (ErfHeadHasItsMeaning.complex (by simp [rubi08_01Rule019LinearPowerTimesErfSquaredSubstitution.heads]) hE)⟩

omit [CharZero 𝕜] in
/-- RUBI 8.1 #20, in any interpretation with these laws. -/
theorem rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) {G : 𝕜 → 𝕜} (hEc : ErfcHeadHasItsMeaning I G) :
    SubstitutionHoldsForAllExponents I P "x" rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitution.conditions rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitution.body rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitution.result rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitution.integrals
        rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitution.substs := by
  intro env hcs t hF
  simp [rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, hEc.head,
      hEc.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  obtain ⟨n, rfl⟩ := ‹∃ n : ℤ, m = n›
  have hb : b ≠ 0 := ‹_›
  have hx := K.ne_zero _ _ hF.self_of_nhds
  have e : b * c + -(a * d) + d * (a + b * t) = b * (c + d * t) := by ring
  have e1 : ((n : 𝕜) + 1) = ((n + 1 : ℤ) : 𝕜) := by push_cast; rfl
  refine ⟨K.defined_affine_nhds (K.int_defined _ _ (e ▸ mul_ne_zero hb hx)), fun Φ H1 =>
    ⟨⟨e1 ▸ K.int_defined _ _ hb, .inl ?_⟩, ?_⟩⟩
  · rw [e1, K.pow_int]; exact zpow_ne_zero _ hb
  have H := (H1.comp t hasDerivAt_const_add_const_mul).const_mul (P.pow b (n + 1))⁻¹
  refine H.congr_deriv ?_
  rw [e, e1, K.pow_int, K.pow_int, K.pow_int, mul_zpow, zpow_add_one₀ hb]
  have h3 := zpow_ne_zero n hb
  field_simp

/-- RUBI 8.1 #20, over ℝ. -/
theorem rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitution.heads rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitution.heads, Heads.erfc], fun E hE => rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (ErfcHeadHasItsMeaning.real (by simp [rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitution.heads]) hE)⟩

/-- RUBI 8.1 #20, over ℂ. -/
theorem rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitution.heads rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitution.heads, Heads.erfc], fun E hE => rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads
      E)
    (ErfcHeadHasItsMeaning.complex (by simp [rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitution.heads]) hE)⟩

omit [CharZero 𝕜] in
/-- RUBI 8.1 #21, in any interpretation with these laws. -/
theorem rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) {G : 𝕜 → 𝕜} (hEi : ErfiHeadHasItsMeaning I G) :
    SubstitutionHoldsForAllExponents I P "x" rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitution.conditions rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitution.body rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitution.result rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitution.integrals
        rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitution.substs := by
  intro env hcs t hF
  simp [rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, hEi.head,
      hEi.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  obtain ⟨n, rfl⟩ := ‹∃ n : ℤ, m = n›
  have hb : b ≠ 0 := ‹_›
  have hx := K.ne_zero _ _ hF.self_of_nhds
  have e : b * c + -(a * d) + d * (a + b * t) = b * (c + d * t) := by ring
  have e1 : ((n : 𝕜) + 1) = ((n + 1 : ℤ) : 𝕜) := by push_cast; rfl
  refine ⟨K.defined_affine_nhds (K.int_defined _ _ (e ▸ mul_ne_zero hb hx)), fun Φ H1 =>
    ⟨⟨e1 ▸ K.int_defined _ _ hb, .inl ?_⟩, ?_⟩⟩
  · rw [e1, K.pow_int]; exact zpow_ne_zero _ hb
  have H := (H1.comp t hasDerivAt_const_add_const_mul).const_mul (P.pow b (n + 1))⁻¹
  refine H.congr_deriv ?_
  rw [e, e1, K.pow_int, K.pow_int, K.pow_int, mul_zpow, zpow_add_one₀ hb]
  have h3 := zpow_ne_zero n hb
  field_simp

/-- RUBI 8.1 #21, over ℝ. -/
theorem rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitution.heads rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitution.heads, Heads.erfi], fun E hE => rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (ErfiHeadHasItsMeaning.real (by simp [rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitution.heads]) hE)⟩

/-- RUBI 8.1 #21, over ℂ. -/
theorem rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitution.heads rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitution.heads, Heads.erfi], fun E hE => rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads
      E)
    (ErfiHeadHasItsMeaning.complex (by simp [rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitution.heads]) hE)⟩

end

end OSR.Rubi
