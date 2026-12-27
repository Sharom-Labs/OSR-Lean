module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter08.Section08_10.StatedVersion4_16Rules001To002
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.PowersOfSquares

@[expose] public section
noncomputable section

/-! # Rubi section 8.10: proofs (core v2 layout, docs/core-v2.md)

Each `…_holdsF` proves a rule in any interpretation with the power laws (`PowerDerivativeLaws`) and the
Bessel function of natural order (`BesselDerivativeLaws`); the statements over ℝ and over ℂ are its instances. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} {J : 𝕜 → 𝕜 → 𝕜}

/-- `I` reads `BesselJ[n, z]` as `J n z`, defined everywhere for a natural number `n`. -/
structure Section08_10.BesselDerivativeLaws (I : FieldInterpretation 𝕜) (J : 𝕜 → 𝕜 → 𝕜) : Prop where
  head : ∀ n z, I.ext.head ⟨"rubi1", "BesselJ"⟩ [n, z] = J n z
  dom : ∀ (n : ℕ) z, I.ext.headDefined ⟨"rubi1", "BesselJ"⟩ [(n : 𝕜), z]
  zero : ∀ z, HasDerivAt (J 0) (-J 1 z) z
  succ : ∀ (n : ℕ) z, HasDerivAt (J (n + 1)) ((J n z - J (n + 2) z) / 2) z

theorem Section08_10.allHeadsHaveMeaning_real : AllHeadsHaveMeaning HeadSemantics.real [Heads.besselJ] := by
  simp [AllHeadsHaveMeaning, Heads.besselJ]

theorem Section08_10.allHeadsHaveMeaning_complex : AllHeadsHaveMeaning HeadSemantics.complex [Heads.besselJ] := by
  simp [AllHeadsHaveMeaning, Heads.besselJ]

theorem Section08_10.BesselDerivativeLaws.real {E : HeadInterpretation ℝ} (hE : E.Admits HeadSemantics.real [Heads.besselJ]) :
    BesselDerivativeLaws (FieldInterpretation.real.withHeadInterpretation E) realBesselJ := by
  have h := hE Heads.besselJ (.head _) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.besselJ] at h
  exact ⟨fun n z => (h [n, z]).1, fun n z => (h [(n : ℝ), z]).2.2 (.inr ⟨n, by simp⟩),
    hasDerivAt_realBesselJ_zero, hasDerivAt_realBesselJ_succ⟩

theorem Section08_10.BesselDerivativeLaws.complex {E : HeadInterpretation ℂ} (hE : E.Admits HeadSemantics.complex [Heads.besselJ]) :
    BesselDerivativeLaws (FieldInterpretation.complex.withHeadInterpretation E) Complex.besselJ := by
  have h := hE Heads.besselJ (.head _) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.besselJ] at h
  exact ⟨fun n z => (h [n, z]).1, fun n z => (h [(n : ℂ), z]).2.2 (.inr ⟨n, by simp⟩),
    hasDerivAt_besselJ_zero, hasDerivAt_besselJ_succ⟩

theorem Section08_10.hasDerivAt_linear (a b t : 𝕜) : HasDerivAt (fun v => a + b * v) b t := by
  simpa using ((hasDerivAt_id t).const_mul b).const_add a

theorem rubi08_10Version4_16Rule001BesselJClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (jc : Section08_10.BesselDerivativeLaws I J) :
    AntiderivativeHoldsForAllExponents I P "x" rubi08_10Version4_16Rule001BesselJClosedForm.conditions rubi08_10Version4_16Rule001BesselJClosedForm.body rubi08_10Version4_16Rule001BesselJClosedForm.result := by
  intro env hcs t hF
  have h0 := fun z => jc.dom 0 z
  rw [Nat.cast_zero] at h0
  simp [rubi08_10Version4_16Rule001BesselJClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, jc.head, h0,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  refine ⟨.inl hcs, ?_⟩
  have H := (((jc.zero _).comp t (Section08_10.hasDerivAt_linear a b t)).fun_neg).mul_const b⁻¹
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by simp)
  field_simp

theorem rubi08_10Version4_16Rule001BesselJClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_10Version4_16Rule001BesselJClosedForm.heads rubi08_10Version4_16Rule001BesselJClosedForm .real :=
  ⟨Section08_10.allHeadsHaveMeaning_real, fun E hE => rubi08_10Version4_16Rule001BesselJClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_10.BesselDerivativeLaws.real hE)⟩

theorem rubi08_10Version4_16Rule001BesselJClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_10Version4_16Rule001BesselJClosedForm.heads rubi08_10Version4_16Rule001BesselJClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_10.allHeadsHaveMeaning_complex, fun E hE =>
    rubi08_10Version4_16Rule001BesselJClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_10.BesselDerivativeLaws.complex hE)⟩

theorem rubi08_10Version4_16Rule002BesselJReduction_holds_of_laws (K : PowerDerivativeLaws I P) (jc : Section08_10.BesselDerivativeLaws I J) (h2 : (2 : 𝕜) ≠ 0)
    (pos : ∀ k : ℤ, I.lt 0 (k : 𝕜) → 0 < k) :
    ReductionHoldsForAllExponents I P "x" rubi08_10Version4_16Rule002BesselJReduction.conditions rubi08_10Version4_16Rule002BesselJReduction.body rubi08_10Version4_16Rule002BesselJReduction.result
      rubi08_10Version4_16Rule002BesselJReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_10Version4_16Rule002BesselJReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, jc.head,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨⟨-, k, hk⟩, ⟨-, hpos⟩, hb⟩ := hcs
  have hk' := (I.toInt?_eq _ _).1 hk
  rw [hk'] at hpos
  obtain ⟨j, hj⟩ : ∃ j : ℕ, 2 * k = j + 1 := ⟨(2 * k - 1).toNat, by have := pos k hpos; omega⟩
  have hn : n = j + 2 := by
    have h3 : (2 : 𝕜) * k = j + 1 := by exact_mod_cast congrArg (Int.cast : ℤ → 𝕜) hj
    rw [← hk'] at h3
    field_simp at h3
    linear_combination h3
  have e1 : n + -1 = (j : 𝕜) + 1 := by rw [hn]; ring
  have e2 : n + -2 = j := by rw [hn]; ring
  have d1 := fun z => jc.dom (j + 1) z
  rw [Nat.cast_succ] at d1
  rw [e1, e2, hn]
  refine ⟨.of_forall fun v => jc.dom j _, fun Φ hΦ => ⟨⟨.of_forall fun v => d1 _, .inl hb⟩, ?_⟩⟩
  have H := ((((jc.succ j _).comp t (Section08_10.hasDerivAt_linear a b t)).const_mul 2).mul_const
    b⁻¹).fun_neg.fun_add hΦ
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by simp)
  field_simp
  ring

theorem rubi08_10Version4_16Rule002BesselJReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_10Version4_16Rule002BesselJReduction.heads rubi08_10Version4_16Rule002BesselJReduction .real :=
  ⟨Section08_10.allHeadsHaveMeaning_real, fun E hE => rubi08_10Version4_16Rule002BesselJReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_10.BesselDerivativeLaws.real hE)
    two_ne_zero fun k (h : (0 : ℝ) < k) => by exact_mod_cast h⟩

theorem rubi08_10Version4_16Rule002BesselJReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_10Version4_16Rule002BesselJReduction.heads rubi08_10Version4_16Rule002BesselJReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_10.allHeadsHaveMeaning_complex, fun E hE => rubi08_10Version4_16Rule002BesselJReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_10.BesselDerivativeLaws.complex hE)
    two_ne_zero fun k h => by
      have h1 : (0 : ℂ).re < (k : ℂ).re := h.2.2
      simpa using h1⟩

end

end OSR.Rubi
