module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_09.LemmasProductLogPositivityAndOpenMap
public import OSR.Rubi.Chapter08.Section08_09.StatedRule044
public import OSR.Rubi.Chapter08.Section08_09.StatedRules001To043
public import OSR.Toolkit.PowerSubstitution
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 8.9: proofs (core v2 layout, docs/core-v2.md)

The rules that substitute `u = a + b x`, `u = 1/x`, or `u = W(x)`, in any interpretation with the
laws of the powers and of the product logarithm; the statements over ℝ and over ℂ are instances. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {W : 𝕜 → 𝕜} {D : Set 𝕜}

/-- RUBI 8.9 #3, in any interpretation with these laws. -/
theorem rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) :
    SubstitutionHoldsForAllExponents I P "x" rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitution.conditions rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitution.body rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitution.result rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitution.integrals
        rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitution.substs := by
  intro env hcs t hF
  simp [rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, wc.head,
    wc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "a" = a, env "b" = b, env "p" =
      p at *
  casesm* _ ∧ _
  obtain ⟨k, rfl⟩ := ‹∃ k : ℤ, m = k›
  have hb : b ≠ 0 := ‹_›
  have hx := K.ne_zero _ _ ‹∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (k : 𝕜)›.self_of_nhds
  have e1 : b * e + -(a * f) + f * (a + b * t) = b * (e + f * t) := by ring
  have e2 : (k : 𝕜) + 1 = ((k + 1 : ℤ) : 𝕜) := by push_cast; rfl
  have h1 : D ∈ 𝓝 (a + b * t) := nhds_affine hb ‹∀ᶠ x in 𝓝 t, a + b * x ∈ D›
  have h2 := K.defined_affine_nhds (K.int_defined _ k (e1 ▸ mul_ne_zero hb hx))
  have h3 := nhds_affine hb (Q := fun u => P.powDefined (c * W u) p) ‹_›
  have h5 : P.powDefined b ((k : 𝕜) + 1) := e2 ▸ K.int_defined _ _ hb
  have h6 : ¬P.pow b ((k : 𝕜) + 1) = 0 := by rw [e2, K.pow_int]; exact zpow_ne_zero _ hb
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  refine ((H1.comp t hasDerivAt_const_add_const_mul).const_mul (P.pow b (k + 1))⁻¹).congr_deriv ?_
  rw [e1, e2, K.pow_int, K.pow_int, K.pow_int, mul_zpow, zpow_add_one₀ hb]
  have h7 := zpow_ne_zero k hb
  field_simp

/-- RUBI 8.9 #3, over ℝ. -/
theorem rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitution.heads rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitution.heads, Heads.productLog],
    fun E hE => rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
      (Section08_09.ProductLogarithmDerivativeLaws.real (hE.of_single_head (by simp [rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitution.heads])))⟩

/-- RUBI 8.9 #3, over ℂ. -/
theorem rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitution.heads rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitution.heads, Heads.productLog],
    fun E hE => rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
      (Section08_09.ProductLogarithmDerivativeLaws.complex (hE.of_single_head (by simp [rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitution.heads])))⟩

/-- RUBI 8.9 #6, in any interpretation with these laws. -/
theorem rubi08_09Rule006PowerOfProductLogOfXPowerSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) (R : InverseAndHalfIntegerPowerLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) :
    SubstitutionHoldsForAllExponents I P "x" rubi08_09Rule006PowerOfProductLogOfXPowerSubstitution.conditions rubi08_09Rule006PowerOfProductLogOfXPowerSubstitution.body rubi08_09Rule006PowerOfProductLogOfXPowerSubstitution.result rubi08_09Rule006PowerOfProductLogOfXPowerSubstitution.integrals
        rubi08_09Rule006PowerOfProductLogOfXPowerSubstitution.substs := by
  intro env hcs t hF
  simp [rubi08_09Rule006PowerOfProductLogOfXPowerSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, wc.head,
    wc.dom, I.toInt?_eq, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "c" = c, env "a" = a, env "n" = n, env "p" = p at *
  casesm* _ ∧ _
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, a * P.pow x n ∈ D := ‹_›
  have h0 : t ≠ 0 := K.ne_zero _ _ hn.self_of_nhds
  have hi : ∀ x, P.powDefined x⁻¹ n → P.powDefined x (-n) ∧ P.pow x (-n) = P.pow x⁻¹ n := fun x h =>
      by
    simpa using R.inv _ _ h
  have h1 : ∀ᶠ x in 𝓝 t⁻¹, P.powDefined x (-n) := (nhds_inv h0 hn).mono fun x h => (hi x h).1
  have h2 : ∀ᶠ x in 𝓝 t⁻¹, a * P.pow x (-n) ∈ D := (nhds_inv h0 (hn.and hD)).mono fun x h => by
    rw [(hi x h.1).2]; exact h.2
  have h3 : ∀ᶠ x in 𝓝 t⁻¹, ¬x = 0 := isOpen_ne.mem_nhds (inv_ne_zero h0)
  have h3'' : ∀ᶠ v in 𝓝 t, v ≠ 0 := isOpen_ne.mem_nhds h0
  have h3' : ∀ᶠ v in 𝓝 t, ¬v = 0 ∨ P.powDefined v (-1) :=
    h3''.mono fun _ => .inl
  have h4 : ∀ᶠ x in 𝓝 t⁻¹, P.powDefined (c * W (a * P.pow x (-n))) p :=
    (nhds_inv h0 (hn.and ‹∀ᶠ x in 𝓝 t, P.powDefined (c * W (a * P.pow x n)) p›)).mono
      fun x h => by rw [(hi x h.1).2]; exact h.2
  have h5 : ∀ᶠ x in 𝓝 t⁻¹, ¬x = 0 ∨ P.powDefined (x ^ 2) (-1) := h3.mono fun _ => .inl
  have et := (R.inv _ _ hn.self_of_nhds).2
  refine ⟨by from_hyps, fun Φ H1 => ?_⟩
  refine (H1.comp t (hasDerivAt_inv h0)).neg.congr_deriv ?_
  rw [et]
  field_simp

/-- RUBI 8.9 #6, over ℝ. -/
theorem rubi08_09Rule006PowerOfProductLogOfXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule006PowerOfProductLogOfXPowerSubstitution.heads rubi08_09Rule006PowerOfProductLogOfXPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule006PowerOfProductLogOfXPowerSubstitution.heads, Heads.productLog],
    fun E hE => rubi08_09Rule006PowerOfProductLogOfXPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (InverseAndHalfIntegerPowerLaws.real E)
      (Section08_09.ProductLogarithmDerivativeLaws.real (hE.of_single_head (by simp [rubi08_09Rule006PowerOfProductLogOfXPowerSubstitution.heads])))⟩

/-- RUBI 8.9 #6, over ℂ. -/
theorem rubi08_09Rule006PowerOfProductLogOfXPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule006PowerOfProductLogOfXPowerSubstitution.heads rubi08_09Rule006PowerOfProductLogOfXPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule006PowerOfProductLogOfXPowerSubstitution.heads, Heads.productLog],
    fun E hE => rubi08_09Rule006PowerOfProductLogOfXPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (InverseAndHalfIntegerPowerLaws.complex E)
      (Section08_09.ProductLogarithmDerivativeLaws.complex (hE.of_single_head (by simp [rubi08_09Rule006PowerOfProductLogOfXPowerSubstitution.heads])))⟩

/-- RUBI 8.9 #10, in any interpretation with these laws. -/
theorem rubi08_09Rule010XPowerTimesPowerOfProductLogOfXPowerSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) (R : InverseAndHalfIntegerPowerLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) :
    SubstitutionHoldsForAllExponents I P "x" rubi08_09Rule010XPowerTimesPowerOfProductLogOfXPowerSubstitution.conditions rubi08_09Rule010XPowerTimesPowerOfProductLogOfXPowerSubstitution.body rubi08_09Rule010XPowerTimesPowerOfProductLogOfXPowerSubstitution.result rubi08_09Rule010XPowerTimesPowerOfProductLogOfXPowerSubstitution.integrals
        rubi08_09Rule010XPowerTimesPowerOfProductLogOfXPowerSubstitution.substs := by
  intro env hcs t hF
  simp [rubi08_09Rule010XPowerTimesPowerOfProductLogOfXPowerSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers,
    wc.head, wc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "c" = c, env "a" = a, env "n" = n, env "p" = p at *
  casesm* _ ∧ _
  obtain ⟨k, rfl⟩ := ‹∃ k : ℤ, m = k›
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, a * P.pow x n ∈ D := ‹_›
  have h0 : t ≠ 0 := K.ne_zero _ _ hn.self_of_nhds
  have hi : ∀ x, P.powDefined x⁻¹ n → P.powDefined x (-n) ∧ P.pow x (-n) = P.pow x⁻¹ n := fun x h =>
      by
    simpa using R.inv _ _ h
  have h1 : ∀ᶠ x in 𝓝 t⁻¹, P.powDefined x (-n) := (nhds_inv h0 hn).mono fun x h => (hi x h).1
  have h2 : ∀ᶠ x in 𝓝 t⁻¹, a * P.pow x (-n) ∈ D := (nhds_inv h0 (hn.and hD)).mono fun x h => by
    rw [(hi x h.1).2]; exact h.2
  have h3 : ∀ᶠ x in 𝓝 t⁻¹, ¬x = 0 := isOpen_ne.mem_nhds (inv_ne_zero h0)
  have h3'' : ∀ᶠ v in 𝓝 t, v ≠ 0 := isOpen_ne.mem_nhds h0
  have h3' : ∀ᶠ v in 𝓝 t, ¬v = 0 ∨ P.powDefined v (-1) :=
    h3''.mono fun _ => .inl
  have h4 : ∀ᶠ x in 𝓝 t⁻¹, P.powDefined (c * W (a * P.pow x (-n))) p :=
    (nhds_inv h0 (hn.and ‹∀ᶠ x in 𝓝 t, P.powDefined (c * W (a * P.pow x n)) p›)).mono
      fun x h => by rw [(hi x h.1).2]; exact h.2
  have e2 : (k : 𝕜) + 2 = ((k + 2 : ℤ) : 𝕜) := by push_cast; rfl
  have h6 : ∀ᶠ x in 𝓝 t⁻¹, P.powDefined x ((k : 𝕜) + 2) :=
    h3.mono fun x hx => e2 ▸ K.int_defined _ _ hx
  have h7 : ∀ x : 𝕜, x ≠ 0 → ¬P.pow x ((k : 𝕜) + 2) = 0 := fun x hx => by
    rw [e2, K.pow_int]; exact zpow_ne_zero _ hx
  have h5 : ∀ᶠ x in 𝓝 t⁻¹, ¬P.pow x ((k : 𝕜) + 2) = 0 ∨
      P.powDefined (P.pow x ((k : 𝕜) + 2)) (-1) := h3.mono fun x hx => .inl (h7 x hx)
  have et := (R.inv _ _ hn.self_of_nhds).2
  refine ⟨by from_hyps, fun Φ H1 => ?_⟩
  refine (H1.comp t (hasDerivAt_inv h0)).neg.congr_deriv ?_
  rw [et, e2, K.pow_int, K.pow_int, inv_zpow, inv_inv, zpow_add₀ h0]
  field_simp

/-- RUBI 8.9 #10, over ℝ. -/
theorem rubi08_09Rule010XPowerTimesPowerOfProductLogOfXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule010XPowerTimesPowerOfProductLogOfXPowerSubstitution.heads rubi08_09Rule010XPowerTimesPowerOfProductLogOfXPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule010XPowerTimesPowerOfProductLogOfXPowerSubstitution.heads, Heads.productLog],
    fun E hE => rubi08_09Rule010XPowerTimesPowerOfProductLogOfXPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (InverseAndHalfIntegerPowerLaws.real E)
      (Section08_09.ProductLogarithmDerivativeLaws.real (hE.of_single_head (by simp [rubi08_09Rule010XPowerTimesPowerOfProductLogOfXPowerSubstitution.heads])))⟩

/-- RUBI 8.9 #10, over ℂ. -/
theorem rubi08_09Rule010XPowerTimesPowerOfProductLogOfXPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule010XPowerTimesPowerOfProductLogOfXPowerSubstitution.heads rubi08_09Rule010XPowerTimesPowerOfProductLogOfXPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule010XPowerTimesPowerOfProductLogOfXPowerSubstitution.heads, Heads.productLog],
    fun E hE => rubi08_09Rule010XPowerTimesPowerOfProductLogOfXPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (InverseAndHalfIntegerPowerLaws.complex E)
      (Section08_09.ProductLogarithmDerivativeLaws.complex (hE.of_single_head (by simp [rubi08_09Rule010XPowerTimesPowerOfProductLogOfXPowerSubstitution.heads])))⟩

/-- RUBI 8.9 #19, in any interpretation with these laws. -/
theorem rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) :
    SubstitutionHoldsForAllExponents I P "x" rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitution.conditions rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitution.body rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitution.result rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitution.integrals
        rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitution.substs := by
  intro env hcs t hF
  simp [rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers,
    wc.head, wc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "d" = d, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  obtain ⟨k, rfl⟩ := ‹∃ k : ℤ, m = k›
  have hb : b ≠ 0 := ‹_›
  have hx := K.ne_zero _ _ ‹∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (k : 𝕜)›.self_of_nhds
  have e1 : b * e + -(a * f) + f * (a + b * t) = b * (e + f * t) := by ring
  have e2 : (k : 𝕜) + 1 = ((k + 1 : ℤ) : 𝕜) := by push_cast; rfl
  have h1 : D ∈ 𝓝 (a + b * t) := nhds_affine hb ‹∀ᶠ x in 𝓝 t, a + b * x ∈ D›
  have h2 := K.defined_affine_nhds (K.int_defined _ k (e1 ▸ mul_ne_zero hb hx))
  have h4 := nhds_affine hb (Q := fun u => ¬d + d * W u = 0 ∨ P.powDefined (d + d * W u) (-1)) ‹_›
  have h5 : P.powDefined b ((k : 𝕜) + 1) := e2 ▸ K.int_defined _ _ hb
  have h6 : ¬P.pow b ((k : 𝕜) + 1) = 0 := by rw [e2, K.pow_int]; exact zpow_ne_zero _ hb
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  refine ((H1.comp t hasDerivAt_const_add_const_mul).const_mul (P.pow b (k + 1))⁻¹).congr_deriv ?_
  rw [e1, e2, K.pow_int, K.pow_int, K.pow_int, mul_zpow, zpow_add_one₀ hb]
  have h7 := zpow_ne_zero k hb
  field_simp

/-- RUBI 8.9 #19, over ℝ. -/
theorem rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitution.heads rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitution.heads, Heads.productLog],
    fun E hE => rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
      (Section08_09.ProductLogarithmDerivativeLaws.real (hE.of_single_head (by simp [rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitution.heads])))⟩

/-- RUBI 8.9 #19, over ℂ. -/
theorem rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitution.heads rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitution.heads, Heads.productLog],
    fun E hE => rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
      (Section08_09.ProductLogarithmDerivativeLaws.complex (hE.of_single_head (by simp [rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitution.heads])))⟩

/-- RUBI 8.9 #20, in any interpretation with these laws. -/
theorem rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) :
    SubstitutionHoldsForAllExponents I P "x" rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitution.conditions rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitution.body rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitution.result rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitution.integrals
        rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitution.substs := by
  intro env hcs t hF
  simp [rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers,
    wc.head, wc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "a" = a, env "b" = b, env "p" =
      p, env "d" = d at *
  casesm* _ ∧ _
  obtain ⟨k, rfl⟩ := ‹∃ k : ℤ, m = k›
  have hb : b ≠ 0 := ‹_›
  have hx := K.ne_zero _ _ ‹∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (k : 𝕜)›.self_of_nhds
  have e1 : b * e + -(a * f) + f * (a + b * t) = b * (e + f * t) := by ring
  have e2 : (k : 𝕜) + 1 = ((k + 1 : ℤ) : 𝕜) := by push_cast; rfl
  have h1 : D ∈ 𝓝 (a + b * t) := nhds_affine hb ‹∀ᶠ x in 𝓝 t, a + b * x ∈ D›
  have h2 := K.defined_affine_nhds (K.int_defined _ k (e1 ▸ mul_ne_zero hb hx))
  have h3 := nhds_affine hb (Q := fun u => P.powDefined (c * W u) p) ‹_›
  have h4 := nhds_affine hb (Q := fun u => ¬d + d * W u = 0 ∨ P.powDefined (d + d * W u) (-1)) ‹_›
  have h5 : P.powDefined b ((k : 𝕜) + 1) := e2 ▸ K.int_defined _ _ hb
  have h6 : ¬P.pow b ((k : 𝕜) + 1) = 0 := by rw [e2, K.pow_int]; exact zpow_ne_zero _ hb
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  refine ((H1.comp t hasDerivAt_const_add_const_mul).const_mul (P.pow b (k + 1))⁻¹).congr_deriv ?_
  rw [e1, e2, K.pow_int, K.pow_int, K.pow_int, mul_zpow, zpow_add_one₀ hb]
  have h7 := zpow_ne_zero k hb
  field_simp

/-- RUBI 8.9 #20, over ℝ. -/
theorem rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitution.heads rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitution.heads, Heads.productLog],
    fun E hE => rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
      (Section08_09.ProductLogarithmDerivativeLaws.real (hE.of_single_head (by simp [rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitution.heads])))⟩

/-- RUBI 8.9 #20, over ℂ. -/
theorem rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitution.heads rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitution.heads, Heads.productLog],
    fun E hE => rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
      (Section08_09.ProductLogarithmDerivativeLaws.complex (hE.of_single_head (by simp [rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitution.heads])))⟩

/-- RUBI 8.9 #21, in any interpretation with these laws. -/
theorem rubi08_09Rule021OneOverLinearInProductLogOfXPowerSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) (R : InverseAndHalfIntegerPowerLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) :
    SubstitutionHoldsForAllExponents I P "x" rubi08_09Rule021OneOverLinearInProductLogOfXPowerSubstitution.conditions rubi08_09Rule021OneOverLinearInProductLogOfXPowerSubstitution.body rubi08_09Rule021OneOverLinearInProductLogOfXPowerSubstitution.result rubi08_09Rule021OneOverLinearInProductLogOfXPowerSubstitution.integrals
        rubi08_09Rule021OneOverLinearInProductLogOfXPowerSubstitution.substs := by
  intro env hcs t hF
  simp [rubi08_09Rule021OneOverLinearInProductLogOfXPowerSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers,
    wc.head, wc.dom, I.toInt?_eq, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "d" = d, env "a" = a, env "n" = n at *
  casesm* _ ∧ _
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, a * P.pow x n ∈ D := ‹_›
  have h0 : t ≠ 0 := K.ne_zero _ _ hn.self_of_nhds
  have hi : ∀ x, P.powDefined x⁻¹ n → P.powDefined x (-n) ∧ P.pow x (-n) = P.pow x⁻¹ n := fun x h =>
      by
    simpa using R.inv _ _ h
  have h1 : ∀ᶠ x in 𝓝 t⁻¹, P.powDefined x (-n) := (nhds_inv h0 hn).mono fun x h => (hi x h).1
  have h2 : ∀ᶠ x in 𝓝 t⁻¹, a * P.pow x (-n) ∈ D := (nhds_inv h0 (hn.and hD)).mono fun x h => by
    rw [(hi x h.1).2]; exact h.2
  have h3 : ∀ᶠ x in 𝓝 t⁻¹, ¬x = 0 := isOpen_ne.mem_nhds (inv_ne_zero h0)
  have h3'' : ∀ᶠ v in 𝓝 t, v ≠ 0 := isOpen_ne.mem_nhds h0
  have h3' : ∀ᶠ v in 𝓝 t, ¬v = 0 ∨ P.powDefined v (-1) :=
    h3''.mono fun _ => .inl
  have hd : d ≠ 0 := ‹_›
  have hw : ∀ z ∈ D, ¬d + d * W z = 0 := fun z hz => by
    rw [show d + d * W z = d * (1 + W z) by ring]
    exact mul_ne_zero hd (wc.one_add_ne z hz)
  have hw0 := hw _ hD.self_of_nhds
  have h5 : ∀ᶠ x in 𝓝 t⁻¹, ¬x = 0 ∧ ¬d + d * W (a * P.pow x (-n)) = 0 ∨
      P.powDefined (x ^ 2 * (d + d * W (a * P.pow x (-n)))) (-1) :=
    (h3.and h2).mono fun x h => .inl ⟨h.1, hw _ h.2⟩
  have et := (R.inv _ _ hn.self_of_nhds).2
  refine ⟨by from_hyps, fun Φ H1 => ?_⟩
  refine (H1.comp t (hasDerivAt_inv h0)).neg.congr_deriv ?_
  rw [et]
  field_simp

/-- RUBI 8.9 #21, over ℝ. -/
theorem rubi08_09Rule021OneOverLinearInProductLogOfXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule021OneOverLinearInProductLogOfXPowerSubstitution.heads rubi08_09Rule021OneOverLinearInProductLogOfXPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule021OneOverLinearInProductLogOfXPowerSubstitution.heads, Heads.productLog],
    fun E hE => rubi08_09Rule021OneOverLinearInProductLogOfXPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (InverseAndHalfIntegerPowerLaws.real E)
      (Section08_09.ProductLogarithmDerivativeLaws.real (hE.of_single_head (by simp [rubi08_09Rule021OneOverLinearInProductLogOfXPowerSubstitution.heads])))⟩

/-- RUBI 8.9 #21, over ℂ. -/
theorem rubi08_09Rule021OneOverLinearInProductLogOfXPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule021OneOverLinearInProductLogOfXPowerSubstitution.heads rubi08_09Rule021OneOverLinearInProductLogOfXPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule021OneOverLinearInProductLogOfXPowerSubstitution.heads, Heads.productLog],
    fun E hE => rubi08_09Rule021OneOverLinearInProductLogOfXPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (InverseAndHalfIntegerPowerLaws.complex E)
      (Section08_09.ProductLogarithmDerivativeLaws.complex (hE.of_single_head (by simp [rubi08_09Rule021OneOverLinearInProductLogOfXPowerSubstitution.heads])))⟩

/-- RUBI 8.9 #28, in any interpretation with these laws. -/
theorem rubi08_09Rule028PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) (R : InverseAndHalfIntegerPowerLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) :
    SubstitutionHoldsForAllExponents I P "x" rubi08_09Rule028PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitution.conditions rubi08_09Rule028PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitution.body rubi08_09Rule028PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitution.result rubi08_09Rule028PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitution.integrals
        rubi08_09Rule028PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitution.substs := by
  intro env hcs t hF
  simp [rubi08_09Rule028PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers,
    wc.head, wc.dom, I.toInt?_eq, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "c" = c, env "a" = a, env "n" = n, env "p" = p, env "d" = d at *
  casesm* _ ∧ _
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, a * P.pow x n ∈ D := ‹_›
  have h0 : t ≠ 0 := K.ne_zero _ _ hn.self_of_nhds
  have hi : ∀ x, P.powDefined x⁻¹ n → P.powDefined x (-n) ∧ P.pow x (-n) = P.pow x⁻¹ n := fun x h =>
      by
    simpa using R.inv _ _ h
  have h1 : ∀ᶠ x in 𝓝 t⁻¹, P.powDefined x (-n) := (nhds_inv h0 hn).mono fun x h => (hi x h).1
  have h2 : ∀ᶠ x in 𝓝 t⁻¹, a * P.pow x (-n) ∈ D := (nhds_inv h0 (hn.and hD)).mono fun x h => by
    rw [(hi x h.1).2]; exact h.2
  have h3 : ∀ᶠ x in 𝓝 t⁻¹, ¬x = 0 := isOpen_ne.mem_nhds (inv_ne_zero h0)
  have h3'' : ∀ᶠ v in 𝓝 t, v ≠ 0 := isOpen_ne.mem_nhds h0
  have h3' : ∀ᶠ v in 𝓝 t, ¬v = 0 ∨ P.powDefined v (-1) :=
    h3''.mono fun _ => .inl
  have h4 : ∀ᶠ x in 𝓝 t⁻¹, P.powDefined (c * W (a * P.pow x (-n))) p :=
    (nhds_inv h0 (hn.and ‹∀ᶠ x in 𝓝 t, P.powDefined (c * W (a * P.pow x n)) p›)).mono
      fun x h => by rw [(hi x h.1).2]; exact h.2
  have hd : d ≠ 0 := ‹_›
  have hw : ∀ z ∈ D, ¬d + d * W z = 0 := fun z hz => by
    rw [show d + d * W z = d * (1 + W z) by ring]
    exact mul_ne_zero hd (wc.one_add_ne z hz)
  have hw0 := hw _ hD.self_of_nhds
  have h5 : ∀ᶠ x in 𝓝 t⁻¹, ¬x = 0 ∧ ¬d + d * W (a * P.pow x (-n)) = 0 ∨
      P.powDefined (x ^ 2 * (d + d * W (a * P.pow x (-n)))) (-1) :=
    (h3.and h2).mono fun x h => .inl ⟨h.1, hw _ h.2⟩
  have et := (R.inv _ _ hn.self_of_nhds).2
  refine ⟨by from_hyps, fun Φ H1 => ?_⟩
  refine (H1.comp t (hasDerivAt_inv h0)).neg.congr_deriv ?_
  rw [et]
  field_simp

/-- RUBI 8.9 #28, over ℝ. -/
theorem rubi08_09Rule028PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule028PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitution.heads rubi08_09Rule028PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule028PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitution.heads, Heads.productLog],
    fun E hE => rubi08_09Rule028PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (InverseAndHalfIntegerPowerLaws.real E)
      (Section08_09.ProductLogarithmDerivativeLaws.real (hE.of_single_head (by simp [rubi08_09Rule028PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitution.heads])))⟩

/-- RUBI 8.9 #28, over ℂ. -/
theorem rubi08_09Rule028PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule028PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitution.heads rubi08_09Rule028PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule028PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitution.heads, Heads.productLog],
    fun E hE => rubi08_09Rule028PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (InverseAndHalfIntegerPowerLaws.complex E)
      (Section08_09.ProductLogarithmDerivativeLaws.complex (hE.of_single_head (by simp [rubi08_09Rule028PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitution.heads])))⟩

/-- RUBI 8.9 #34, in any interpretation with these laws. -/
theorem rubi08_09Rule034XPowerOverLinearInProductLogOfXPowerSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) (R : InverseAndHalfIntegerPowerLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) :
    SubstitutionHoldsForAllExponents I P "x" rubi08_09Rule034XPowerOverLinearInProductLogOfXPowerSubstitution.conditions rubi08_09Rule034XPowerOverLinearInProductLogOfXPowerSubstitution.body rubi08_09Rule034XPowerOverLinearInProductLogOfXPowerSubstitution.result rubi08_09Rule034XPowerOverLinearInProductLogOfXPowerSubstitution.integrals
        rubi08_09Rule034XPowerOverLinearInProductLogOfXPowerSubstitution.substs := by
  intro env hcs t hF
  simp [rubi08_09Rule034XPowerOverLinearInProductLogOfXPowerSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers,
    wc.head, wc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "d" = d, env "a" = a, env "n" = n at *
  casesm* _ ∧ _
  obtain ⟨k, rfl⟩ := ‹∃ k : ℤ, m = k›
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, a * P.pow x n ∈ D := ‹_›
  have h0 : t ≠ 0 := K.ne_zero _ _ hn.self_of_nhds
  have hi : ∀ x, P.powDefined x⁻¹ n → P.powDefined x (-n) ∧ P.pow x (-n) = P.pow x⁻¹ n := fun x h =>
      by
    simpa using R.inv _ _ h
  have h1 : ∀ᶠ x in 𝓝 t⁻¹, P.powDefined x (-n) := (nhds_inv h0 hn).mono fun x h => (hi x h).1
  have h2 : ∀ᶠ x in 𝓝 t⁻¹, a * P.pow x (-n) ∈ D := (nhds_inv h0 (hn.and hD)).mono fun x h => by
    rw [(hi x h.1).2]; exact h.2
  have h3 : ∀ᶠ x in 𝓝 t⁻¹, ¬x = 0 := isOpen_ne.mem_nhds (inv_ne_zero h0)
  have h3'' : ∀ᶠ v in 𝓝 t, v ≠ 0 := isOpen_ne.mem_nhds h0
  have h3' : ∀ᶠ v in 𝓝 t, ¬v = 0 ∨ P.powDefined v (-1) :=
    h3''.mono fun _ => .inl
  have hd : d ≠ 0 := ‹_›
  have hw : ∀ z ∈ D, ¬d + d * W z = 0 := fun z hz => by
    rw [show d + d * W z = d * (1 + W z) by ring]
    exact mul_ne_zero hd (wc.one_add_ne z hz)
  have hw0 := hw _ hD.self_of_nhds
  have e2 : (k : 𝕜) + 2 = ((k + 2 : ℤ) : 𝕜) := by push_cast; rfl
  have h6 : ∀ᶠ x in 𝓝 t⁻¹, P.powDefined x ((k : 𝕜) + 2) :=
    h3.mono fun x hx => e2 ▸ K.int_defined _ _ hx
  have h7 : ∀ x : 𝕜, x ≠ 0 → ¬P.pow x ((k : 𝕜) + 2) = 0 := fun x hx => by
    rw [e2, K.pow_int]; exact zpow_ne_zero _ hx
  have h5 : ∀ᶠ x in 𝓝 t⁻¹, ¬P.pow x ((k : 𝕜) + 2) = 0 ∧ ¬d + d * W (a * P.pow x (-n)) = 0 ∨
      P.powDefined (P.pow x ((k : 𝕜) + 2) * (d + d * W (a * P.pow x (-n)))) (-1) :=
    (h3.and h2).mono fun x h => .inl ⟨h7 x h.1, hw _ h.2⟩
  have et := (R.inv _ _ hn.self_of_nhds).2
  refine ⟨by from_hyps, fun Φ H1 => ?_⟩
  refine (H1.comp t (hasDerivAt_inv h0)).neg.congr_deriv ?_
  rw [et, e2, K.pow_int, K.pow_int, inv_zpow, inv_inv, zpow_add₀ h0]
  field_simp

/-- RUBI 8.9 #34, over ℝ. -/
theorem rubi08_09Rule034XPowerOverLinearInProductLogOfXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule034XPowerOverLinearInProductLogOfXPowerSubstitution.heads rubi08_09Rule034XPowerOverLinearInProductLogOfXPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule034XPowerOverLinearInProductLogOfXPowerSubstitution.heads, Heads.productLog],
    fun E hE => rubi08_09Rule034XPowerOverLinearInProductLogOfXPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (InverseAndHalfIntegerPowerLaws.real E)
      (Section08_09.ProductLogarithmDerivativeLaws.real (hE.of_single_head (by simp [rubi08_09Rule034XPowerOverLinearInProductLogOfXPowerSubstitution.heads])))⟩

/-- RUBI 8.9 #34, over ℂ. -/
theorem rubi08_09Rule034XPowerOverLinearInProductLogOfXPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule034XPowerOverLinearInProductLogOfXPowerSubstitution.heads rubi08_09Rule034XPowerOverLinearInProductLogOfXPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule034XPowerOverLinearInProductLogOfXPowerSubstitution.heads, Heads.productLog],
    fun E hE => rubi08_09Rule034XPowerOverLinearInProductLogOfXPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (InverseAndHalfIntegerPowerLaws.complex E)
      (Section08_09.ProductLogarithmDerivativeLaws.complex (hE.of_single_head (by simp [rubi08_09Rule034XPowerOverLinearInProductLogOfXPowerSubstitution.heads])))⟩

/-- RUBI 8.9 #43, in any interpretation with these laws. -/
theorem rubi08_09Rule043XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) (R : InverseAndHalfIntegerPowerLaws I P) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) :
    SubstitutionHoldsForAllExponents I P "x" rubi08_09Rule043XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitution.conditions rubi08_09Rule043XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitution.body rubi08_09Rule043XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitution.result rubi08_09Rule043XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitution.integrals
        rubi08_09Rule043XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitution.substs := by
  intro env hcs t hF
  simp [rubi08_09Rule043XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers,
    wc.head, wc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "c" = c, env "a" = a, env "n" = n, env "p" = p, env "d" = d at *
  casesm* _ ∧ _
  obtain ⟨k, rfl⟩ := ‹∃ k : ℤ, m = k›
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, a * P.pow x n ∈ D := ‹_›
  have h0 : t ≠ 0 := K.ne_zero _ _ hn.self_of_nhds
  have hi : ∀ x, P.powDefined x⁻¹ n → P.powDefined x (-n) ∧ P.pow x (-n) = P.pow x⁻¹ n := fun x h =>
      by
    simpa using R.inv _ _ h
  have h1 : ∀ᶠ x in 𝓝 t⁻¹, P.powDefined x (-n) := (nhds_inv h0 hn).mono fun x h => (hi x h).1
  have h2 : ∀ᶠ x in 𝓝 t⁻¹, a * P.pow x (-n) ∈ D := (nhds_inv h0 (hn.and hD)).mono fun x h => by
    rw [(hi x h.1).2]; exact h.2
  have h3 : ∀ᶠ x in 𝓝 t⁻¹, ¬x = 0 := isOpen_ne.mem_nhds (inv_ne_zero h0)
  have h3'' : ∀ᶠ v in 𝓝 t, v ≠ 0 := isOpen_ne.mem_nhds h0
  have h3' : ∀ᶠ v in 𝓝 t, ¬v = 0 ∨ P.powDefined v (-1) :=
    h3''.mono fun _ => .inl
  have h4 : ∀ᶠ x in 𝓝 t⁻¹, P.powDefined (c * W (a * P.pow x (-n))) p :=
    (nhds_inv h0 (hn.and ‹∀ᶠ x in 𝓝 t, P.powDefined (c * W (a * P.pow x n)) p›)).mono
      fun x h => by rw [(hi x h.1).2]; exact h.2
  have hd : d ≠ 0 := ‹_›
  have hw : ∀ z ∈ D, ¬d + d * W z = 0 := fun z hz => by
    rw [show d + d * W z = d * (1 + W z) by ring]
    exact mul_ne_zero hd (wc.one_add_ne z hz)
  have hw0 := hw _ hD.self_of_nhds
  have e2 : (k : 𝕜) + 2 = ((k + 2 : ℤ) : 𝕜) := by push_cast; rfl
  have h6 : ∀ᶠ x in 𝓝 t⁻¹, P.powDefined x ((k : 𝕜) + 2) :=
    h3.mono fun x hx => e2 ▸ K.int_defined _ _ hx
  have h7 : ∀ x : 𝕜, x ≠ 0 → ¬P.pow x ((k : 𝕜) + 2) = 0 := fun x hx => by
    rw [e2, K.pow_int]; exact zpow_ne_zero _ hx
  have h5 : ∀ᶠ x in 𝓝 t⁻¹, ¬P.pow x ((k : 𝕜) + 2) = 0 ∧ ¬d + d * W (a * P.pow x (-n)) = 0 ∨
      P.powDefined (P.pow x ((k : 𝕜) + 2) * (d + d * W (a * P.pow x (-n)))) (-1) :=
    (h3.and h2).mono fun x h => .inl ⟨h7 x h.1, hw _ h.2⟩
  have et := (R.inv _ _ hn.self_of_nhds).2
  refine ⟨by from_hyps, fun Φ H1 => ?_⟩
  refine (H1.comp t (hasDerivAt_inv h0)).neg.congr_deriv ?_
  rw [et, e2, K.pow_int, K.pow_int, inv_zpow, inv_inv, zpow_add₀ h0]
  field_simp

/-- RUBI 8.9 #43, over ℝ. -/
theorem rubi08_09Rule043XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule043XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitution.heads rubi08_09Rule043XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule043XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitution.heads, Heads.productLog],
    fun E hE => rubi08_09Rule043XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (InverseAndHalfIntegerPowerLaws.real E)
      (Section08_09.ProductLogarithmDerivativeLaws.real (hE.of_single_head (by simp [rubi08_09Rule043XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitution.heads])))⟩

/-- RUBI 8.9 #43, over ℂ. -/
theorem rubi08_09Rule043XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule043XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitution.heads rubi08_09Rule043XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule043XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitution.heads, Heads.productLog],
    fun E hE => rubi08_09Rule043XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (InverseAndHalfIntegerPowerLaws.complex E)
      (Section08_09.ProductLogarithmDerivativeLaws.complex (hE.of_single_head (by simp [rubi08_09Rule043XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitution.heads])))⟩

/-- RUBI 8.9 #44, in any interpretation with these laws. -/
theorem rubi08_09Rule044FunctionOfProductLogSubstitution_holds_of_laws (C : TrigAndExpLaws I) (wc : Section08_09.ProductLogarithmDerivativeLaws I W D) (wo : Section08_09.ProductLogarithmOpenMapLaws I W D) :
    SubstitutionHoldsForAllExponents I P "x" rubi08_09Rule044FunctionOfProductLogSubstitution.conditions rubi08_09Rule044FunctionOfProductLogSubstitution.body rubi08_09Rule044FunctionOfProductLogSubstitution.result rubi08_09Rule044FunctionOfProductLogSubstitution.integrals
        rubi08_09Rule044FunctionOfProductLogSubstitution.substs := by
  intro env hcs t hF
  simp [rubi08_09Rule044FunctionOfProductLogSubstitution, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers,
    wc.head, wc.dom] at hcs hF ⊢
  casesm* _ ∧ _
  have hD : D ∈ 𝓝 t := ‹_›
  have h1 : ∀ᶠ u in 𝓝 (W t), I.ext.fnDefined "u" [u] := by
    rw [← wo.map_nhds _ (mem_of_mem_nhds hD)]; exact ‹∀ᶠ x in 𝓝 t, I.ext.fnDefined "u" [W x]›
  refine ⟨⟨hD, h1⟩, fun Φ H => (H.comp t (wo.deriv _ (mem_of_mem_nhds hD))).congr_deriv ?_⟩
  have hw1 := wc.one_add_ne _ (mem_of_mem_nhds hD)
  have hX := C.exp_ne (W t)
  field_simp
  ring

/-- RUBI 8.9 #44, over ℝ. -/
theorem rubi08_09Rule044FunctionOfProductLogSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule044FunctionOfProductLogSubstitution.heads rubi08_09Rule044FunctionOfProductLogSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule044FunctionOfProductLogSubstitution.heads, Heads.productLog],
    fun E hE => rubi08_09Rule044FunctionOfProductLogSubstitution_holds_of_laws (TrigAndExpLaws.realWithHeads E)
      (Section08_09.ProductLogarithmDerivativeLaws.real (hE.of_single_head (by simp [rubi08_09Rule044FunctionOfProductLogSubstitution.heads])))
      (Section08_09.ProductLogarithmOpenMapLaws.real E)⟩

/-- RUBI 8.9 #44, over ℂ. -/
theorem rubi08_09Rule044FunctionOfProductLogSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule044FunctionOfProductLogSubstitution.heads rubi08_09Rule044FunctionOfProductLogSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule044FunctionOfProductLogSubstitution.heads, Heads.productLog],
    fun E hE => rubi08_09Rule044FunctionOfProductLogSubstitution_holds_of_laws (TrigAndExpLaws.complexWithHeads E)
      (Section08_09.ProductLogarithmDerivativeLaws.complex (hE.of_single_head (by simp [rubi08_09Rule044FunctionOfProductLogSubstitution.heads])))
      (Section08_09.ProductLogarithmOpenMapLaws.complex E)⟩

end

end OSR.Rubi
