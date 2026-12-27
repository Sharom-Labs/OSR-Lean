module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_08.StatedRules002To026
public import OSR.Toolkit.PolyLog
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter08.Section08_08.Lemmas
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.LogAbs
import OSR.Toolkit.PowerSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 8.8: `PolyLog[2, c (a + b x)] / (d + e x)` (core v2 layout, docs/core-v2.md)

By parts, with `Li₂(z)' = -ln(1 - z)/z`.  The rule leaves out the point where `a + b x = 0`, and
over ℂ the cut of `ln(d + e x)`; for ℝ `rule13_corrected` has `ln |d + e x|`, and leaves out the point only. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The formula for a function `l` with `l(d + e x)' = e / (d + e x)`. -/
theorem Section08_08.hasDerivAt_ln_mul_polyLog [CharZero 𝕜] {l ln2 Li Φ : 𝕜 → 𝕜} {a b c d e t : 𝕜} (he : e ≠ 0)
    (hu : d + e * t ≠ 0) (hl : HasDerivAt l (d + e * t)⁻¹ (d + e * t))
    (hL : HasDerivAt (fun v => Li (c * (a + b * v))) (-(ln2 t * b * (a + b * t)⁻¹)) t)
    (hΦ : HasDerivAt Φ (l (d + e * t) * ln2 t * (a + b * t)⁻¹) t) :
    HasDerivAt (fun v => l (d + e * v) * Li (c * (a + b * v)) * e⁻¹ + b * e⁻¹ * Φ v)
      (Li (c * (a + b * t)) * (d + e * t)⁻¹) t := by
  have h1 := hl.comp t (((hasDerivAt_id' t).const_mul e).const_add d)
  refine (((h1.fun_mul hL).mul_const e⁻¹).fun_add (hΦ.const_mul (b * e⁻¹))).congr_deriv ?_
  simp only [Function.comp]
  field_simp
  ring

variable {I : FieldInterpretation 𝕜} {P : PowerExtension I} {Lis : 𝕜 → 𝕜 → 𝕜} {DLis : Set 𝕜}

/-- `Li₂(c (a + b x))'`. -/
theorem Section08_08.hasDerivAt_polyLog_linear [CharZero 𝕜] (pl : PolyLogDerivativeLaws I Lis DLis) {a b c t : 𝕜} (hc : c ≠ 0)
    (hz : a + b * t ≠ 0) (hD : c * (a + b * t) ∈ DLis) :
    HasDerivAt (fun v => Lis 2 (c * (a + b * v)))
      (-(I.ln (1 - c * (a + b * t)) * b * (a + b * t)⁻¹)) t := by
  have H := (pl.deriv 2 _ hD (mul_ne_zero hc hz)).comp t
    ((hasDerivAt_const_add_const_mul (a := a) (b := b)).const_mul c)
  rw [show (2 : 𝕜) - 1 = 1 by norm_num, pl.one _ hD] at H
  refine H.congr_deriv ?_
  field_simp

/-- RUBI 8.8 #13 off the cut of `ln(d + e x)`, in any interpretation with these laws. -/
theorem rubi08_08Rule013PolylogOfLinearOverLinearReduction_holdsAwayFromExcludedPointsWithPowers [CharZero 𝕜] (K : PowerDerivativeLaws I P) (pl : PolyLogDerivativeLaws I Lis DLis)
    (hone : ∀ z ∈ DLis, I.lnDefined (1 - z)) {Off : 𝕜 → Prop}
    (hP : ∀ u, P.powDefined u (1 / 2) ↔ Off u)
    (hln : ∀ z, Off z → I.lnDefined z ∧ z ≠ 0 ∧ HasDerivAt I.ln z⁻¹ z) :
    (rubi08_08Rule013PolylogOfLinearOverLinearReduction.awayFromBranchCuts [.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))]).HoldsAwayFromExcludedPointsWithPowers I P := by
  constructor
  · intro env hc t _ e he
    obtain rfl := List.mem_singleton.1 he
    have hb : env "b" ≠ 0 := by
      simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc (.ne (.var "b") (.int 0)) (by simp [rubi08_08Rule013PolylogOfLinearOverLinearReduction, CalculusRule.awayFromBranchCuts])
    simpa [rubi08_08Rule013PolylogOfLinearOverLinearReduction, CalculusRule.awayFromBranchCuts, DefinedWithPowers, evalWithPowers] using eventually_ne_zero_linear (env "a") hb t
  refine reductionHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_
  simp only [ExcludedExpressionsNonzeroNear, CalculusRule.awayFromBranchCuts, rubi08_08Rule013PolylogOfLinearOverLinearReduction, definedWithPowers_undefinedOnBranchCutsOf hP, evalWithPowers_undefinedOnBranchCutsOf] at hcs hF ⊢
  simp [ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, pl.head,
    pl.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "d" = d, env "e" = e, env "c" = c, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  have hc : c ≠ 0 := ‹_›
  have he : e ≠ 0 := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, c * (a + b * x) ∈ DLis := ‹_›
  have hz : ∀ᶠ x in 𝓝 t, ¬a + b * x = 0 := ‹_›
  have hO : ∀ᶠ x in 𝓝 t, Off (d + e * x) := ‹_›
  have e1 : ∀ x, 1 + -(a * c) + -(b * c * x) = 1 - c * (a + b * x) := fun x => by ring
  have h1 : ∀ᶠ x in 𝓝 t, I.lnDefined (1 + -(a * c) + -(b * c * x)) :=
    hD.mono fun x h => e1 x ▸ hone _ h
  have h2 : ∀ᶠ x in 𝓝 t, ¬a + b * x = 0 ∨ P.powDefined (a + b * x) (-1) := hz.mono fun _ => .inl
  have h3 : ∀ᶠ x in 𝓝 t, I.lnDefined (d + e * x) := hO.mono fun x h => (hln _ h).1
  refine ⟨by from_hyps, fun Φ H3 => ⟨by from_hyps, ?_⟩⟩
  have hO' := hln _ hO.self_of_nhds
  rw [e1] at H3
  exact Section08_08.hasDerivAt_ln_mul_polyLog (ln2 := fun x => I.ln (1 - c * (a + b * x))) he
    hO'.2.1 hO'.2.2 (Section08_08.hasDerivAt_polyLog_linear pl hc hz.self_of_nhds hD.self_of_nhds) H3

/-- RUBI 8.8 #13, over ℂ off the branch cut of `ln(d + e x)`. -/
theorem rubi08_08Rule013PolylogOfLinearOverLinearReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule013PolylogOfLinearOverLinearReduction.heads rubi08_08Rule013PolylogOfLinearOverLinearReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_08Rule013PolylogOfLinearOverLinearReduction.heads, Heads.polyLog], fun E hE => ⟨branchCutsAreThin_of_within_of_hasNonzeroDerivativeNear (x := "x") (by decide)
      fun env hcs t _ e he => by
        obtain rfl := List.mem_singleton.1 he
        have h := ne_zero_of_conditionHoldsWithPowers hcs "e" (by simp [rubi08_08Rule013PolylogOfLinearOverLinearReduction])
        exact (((HasNonzeroDerivativeNear.var t).const_mul h).const_add (env "d")).congr fun v => by simp [evalWithPowers],
    rubi08_08Rule013PolylogOfLinearOverLinearReduction_holdsAwayFromExcludedPointsWithPowers (PowerDerivativeLaws.complexWithHeads E)
      (PolyLogDerivativeLaws.complex (hE.of_single_head (by simp [rubi08_08Rule013PolylogOfLinearOverLinearReduction.heads])))
      (fun z hz => (Section08_08.hasDerivAt_ln_at_one_sub_complex E z hz).1) complex_power_half_defined_iff_mem_slitPlane
      fun z hz => ⟨Complex.slitPlane_ne_zero hz, Complex.slitPlane_ne_zero hz, Complex.hasDerivAt_log hz⟩⟩⟩

/-- `rubi08_08Rule013PolylogOfLinearOverLinearReduction` for ℝ, with `ln |d + e x|` instead of `ln(d + e x)`. -/
def rubi08_08Rule013PolylogOfLinearOverLinearReductionCorrected : CalculusRule := {rubi08_08Rule013PolylogOfLinearOverLinearReduction with
  id := rubi08_08Rule013PolylogOfLinearOverLinearReduction.id ++ "Corrected"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "e") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))))]
  offCutComplex := []}

noncomputable def rubi08_08Rule013PolylogOfLinearOverLinearReductionCorrected.heads : List HeadSemantics := [OSR.Heads.polyLog]

theorem rubi08_08Rule013PolylogOfLinearOverLinearReductionCorrected_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule013PolylogOfLinearOverLinearReductionCorrected.heads rubi08_08Rule013PolylogOfLinearOverLinearReductionCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi08_08Rule013PolylogOfLinearOverLinearReductionCorrected.heads, Heads.polyLog], fun E hE => ⟨?_, ?_⟩⟩
  · intro env hc t _ e he
    obtain rfl := List.mem_singleton.1 he
    have hb := ne_zero_of_conditionHoldsWithPowers hc "b" (by simp [rubi08_08Rule013PolylogOfLinearOverLinearReductionCorrected, rubi08_08Rule013PolylogOfLinearOverLinearReduction])
    simpa [rubi08_08Rule013PolylogOfLinearOverLinearReductionCorrected, rubi08_08Rule013PolylogOfLinearOverLinearReduction, DefinedWithPowers, evalWithPowers] using eventually_ne_zero_linear (env "a") hb t
  have K := PowerDerivativeLaws.realWithHeads E
  have pl := PolyLogDerivativeLaws.real (E := E) (hE.of_single_head (by simp [rubi08_08Rule013PolylogOfLinearOverLinearReductionCorrected.heads]))
  refine reductionHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_
  simp [ExcludedExpressionsNonzeroNear, rubi08_08Rule013PolylogOfLinearOverLinearReductionCorrected, rubi08_08Rule013PolylogOfLinearOverLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues,
    pl.head, pl.dom, K.pow_neg_one, ln_abs_real, abs_defined_real,
    ln_defined_abs_real] at hcs hF ⊢
  generalize env "d" = d, env "e" = e, env "c" = c, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  have hc : c ≠ 0 := ‹_›
  have he : e ≠ 0 := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, c * (a + b * x) < 1 := ‹_›
  have hz : ∀ᶠ x in 𝓝 t, ¬a + b * x = 0 := ‹_›
  have hu : ∀ᶠ x in 𝓝 t, ¬d + e * x = 0 := (‹∀ᶠ x in 𝓝 t, _ ∨ _› : ∀ᶠ x in 𝓝 t, ¬d + e * x = 0 ∨
    (PowerExtension.realWithHeads E).powDefined (d + e * x) (-1)).mono fun x h => h.elim id fun h => K.ne_zero _ _ h
  have e1 : ∀ x, 1 + -(a * c) + -(b * c * x) = 1 - c * (a + b * x) := fun x => by ring
  have h1 : ∀ᶠ x in 𝓝 t, (FieldInterpretation.real.withHeadInterpretation E).lnDefined (1 + -(a * c) + -(b * c * x)) :=
    hD.mono fun x h => e1 x ▸ (Section08_08.hasDerivAt_ln_at_one_sub_real E _ h).1
  have h2 : ∀ᶠ x in 𝓝 t, ¬a + b * x = 0 ∨ (PowerExtension.realWithHeads E).powDefined (a + b * x) (-1) :=
    hz.mono fun _ => .inl
  refine ⟨by from_hyps, fun Φ H3 => ⟨by from_hyps, ?_⟩⟩
  rw [e1] at H3
  exact Section08_08.hasDerivAt_ln_mul_polyLog (l := Real.log)
    (ln2 := fun x => (FieldInterpretation.real.withHeadInterpretation E).ln (1 - c * (a + b * x))) he
    hu.self_of_nhds (Real.hasDerivAt_log hu.self_of_nhds)
    (Section08_08.hasDerivAt_polyLog_linear pl hc hz.self_of_nhds hD.self_of_nhds) H3

end

end OSR.Rubi
