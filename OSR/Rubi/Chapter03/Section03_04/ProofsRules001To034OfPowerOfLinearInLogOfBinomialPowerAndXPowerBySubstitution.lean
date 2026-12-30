module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_04.StatedRules001To038AndUnreleasedRule039
public import OSR.Toolkit.PolyLog
public import OSR.Toolkit.ReadsDerivative
public import OSR.Toolkit.RootSubstitution
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.PolyLogArcs
import OSR.Toolkit.PowerSubstitution
import OSR.Rubi.Chapter03.Section03_04.RefutationsOfWrittenDilogarithm -- shake: keep (export discovers this refutation here)

@[expose] public section
noncomputable section

/-! # Rubi section 3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.x rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.conditions rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.body rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.result
      rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.integrals rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inr (.inl ⟨"h", by decide, by decide, fun _ hc => env_ne_zero_of_condition_ne_zero
  (hc _ (List.mem_of_getElem? (i := 4) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.root_pow K r) (.pow (.linear_of_scaled_root_substitution K r
    (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl)))) (.var rfl) (by decide))) (.pow
    (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.app2 _ (.var rfl) (.pow (.app2 _ (.var rfl)
    (.mul_pow_integer_parameter_of_scaled_root_substitution K r (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl))) (hc _
    (List.mem_of_getElem? (i := 2) rfl)))) (.var rfl) (by decide)))))) (.var rfl) (by decide))

theorem rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.heads rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.heads, Heads.denominator], fun E hE => rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.heads rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.heads, Heads.denominator], fun E hE => rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.x rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.conditions rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.body rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.result
      rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.integrals rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inr (.inl ⟨"h", by decide, by decide, fun _ hc => env_ne_zero_of_condition_ne_zero
  (hc _ (List.mem_of_getElem? (i := 4) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.root_pow K r) (.pow (.app2 _ (.var rfl)
    (.mul_pow_integer_parameter_of_scaled_root_substitution K r (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl))) (hc _
    (List.mem_of_getElem? (i := 3) rfl)))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl)
    (.app2 _ (.var rfl) (.app1 _ (.app2 _ (.var rfl) (.pow (.app2 _ (.var rfl) (.mul_pow_integer_parameter_of_scaled_root_substitution K r
    (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl))) (hc _ (List.mem_of_getElem? (i := 2)
    rfl)))) (.var rfl) (by decide)))))) (.var rfl) (by decide))

theorem rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.heads rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.heads, Heads.denominator], fun E hE => rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.heads rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.heads, Heads.denominator], fun E hE => rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.heads]) _ rfl)⟩

end

/-! `Li₂(1 - u)` for a rational function `u`. -/

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {Lis : 𝕜 → 𝕜 → 𝕜} {DLis : Set 𝕜}

/-- RUBI 3.4 #30, in any interpretation with these laws. -/
theorem rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedForm_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (pl : PolyLogDerivativeLaws I Lis DLis)
    (hD : DerivativeHeadHasItsMeaning I) (ha : AgreeHeadHasItsMeaning I)
    (hpoly : ∀ f, I.ext.pred ⟨"rubi1", "PolyQ"⟩ [f] [] ↔ Heads.IsPolynomialFunction f)
    (hln : ∀ z, I.lnDefined z → z ≠ 0 ∧ 1 - z ∈ DLis) (hl0 : DifferentiableAt 𝕜 (Lis 2) 0) :
    AntiderivativeHoldsForAllExponents I P "x" rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedForm.conditions rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedForm.body rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedForm.result := by
  intro env hcs t hF
  simp [rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodies, pl.head, pl.dom,
    K.pow_neg_one, hD.val, hD.dom, ha _ _, hpoly, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers] at hcs hF ⊢
  generalize env "m" = m at *
  obtain ⟨⟨n, hn⟩, -, ⟨-, pp, hp⟩, ⟨-, pq, hq⟩, ⟨⟨-, hk, -⟩, hag⟩, m0⟩ := hcs
  obtain ⟨⟨hP, hPm⟩, ⟨hp1, hq1, hq2⟩, hL⟩ := hF
  have hq3 := hq2.mono fun v hv => K.ne_zero_of_ne_zero_or_powDefined_neg_one hv
  obtain rfl : m = n := (I.toInt?_eq _ _).1 hn
  have hag := hag t
  have hu : DifferentiableAt 𝕜 (fun v => I.ext.fn "p" [v] * (I.ext.fn "q" [v])⁻¹) t := by
    have hp' : ∀ v, I.ext.fn "p" [v] = pp.eval v := fun v => (hp v).2
    have hq' : ∀ v, I.ext.fn "q" [v] = pq.eval v := fun v => (hq v).2
    simp only [hp', hq'] at hq3 ⊢
    exact (Polynomial.differentiableAt pp).fun_mul ((Polynomial.differentiableAt pq).fun_inv
      hq3.self_of_nhds)
  have hag := hag hP.self_of_nhds hPm.self_of_nhds
    hp1.self_of_nhds hq1.self_of_nhds hq2.self_of_nhds hk t hp1.self_of_nhds hq1.self_of_nhds
    hq3.self_of_nhds hp1 hq1 hq3 hu
  rw [K.pow_int] at hag
  have hL' : ∀ᶠ x in 𝓝 t, 1 + -(I.ext.fn "p" [x] * (I.ext.fn "q" [x])⁻¹) ∈ DLis :=
    hL.mono fun x h => by rw [← sub_eq_add_neg]; exact (hln _ h).2
  refine ⟨⟨hk, ⟨hp1, hq1, hq2⟩, hL'⟩, ?_⟩
  rw [K.pow_int]
  generalize hu' : (fun v => I.ext.fn "p" [v] * (I.ext.fn "q" [v])⁻¹) = u at *
  have eu : ∀ v, I.ext.fn "p" [v] * (I.ext.fn "q" [v])⁻¹ = u v := fun v => congrFun hu' v
  simp only [eu] at *
  have hw := hu.hasDerivAt.fun_neg.const_add 1
  by_cases h0 : 1 + -u t = 0
  · -- `u = 1`: the integrand and `k u'` are `0`
    rw [h0, mul_zero] at hag
    have h1 : I.ln (u t) = 0 := by
      have := pl.one _ hL'.self_of_nhds
      rw [h0, pl.zero, sub_zero] at this
      rw [show u t = 1 by linear_combination -h0]
      exact neg_eq_zero.1 this.symm
    have H := HasDerivAt.comp (h₂ := Lis 2) t (by rw [h0]; exact hl0.hasDerivAt) hw
    refine (H.const_mul _).congr_deriv ?_
    rw [h1, mul_zero]
    linear_combination deriv (Lis 2) 0 * hag
  · have H := pl.comp (s := 1) (w := fun x => 1 + -u x) (ρ := -deriv u t * (1 + -u t)⁻¹)
      hL'.self_of_nhds h0 (hw.congr_deriv (by field_simp))
    rw [one_add_one_eq_two, pl.one _ hL'.self_of_nhds, show 1 - (1 + -u t) = u t by ring] at H
    refine (H.const_mul _).congr_deriv ?_
    have hi := mul_inv_cancel₀ h0
    linear_combination (-(I.ln (u t) * (1 + -u t)⁻¹)) * hag +
      I.ext.fn "Pq" [t] ^ n * I.ln (u t) * hi

/-- RUBI 3.4 #30, over ℝ. -/
theorem rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedForm.heads rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedForm.heads, Heads.polyLog, Heads.derivative, Heads.isPolynomial, Heads.agree],
    fun E hE => rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
      (PolyLogDerivativeLaws.real (HeadInterpretation.Admits.of_single_head hE (by simp [rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedForm.heads])))
      (derivativeHeadHasItsMeaning_real (by simp [rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedForm.heads]) hE) (agreeHeadHasItsMeaning_real (by simp [rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedForm.heads]) hE)
      (fun f => hE Heads.isPolynomial (by simp [rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedForm.heads]) _ rfl [f] [])
      (fun z hz => ⟨(show 0 < z from hz).ne', show 1 - z < 1 by linarith [show 0 < z from hz]⟩)
      (by
        have h := (Heads.differentiableAt_complexPolyLog (2 : ℝ)
          (Heads.ofReal_mem_polyLogPlane.2 zero_lt_one)).hasDerivAt.real_of_complex
        exact h.differentiableAt)⟩

end

end OSR.Rubi
