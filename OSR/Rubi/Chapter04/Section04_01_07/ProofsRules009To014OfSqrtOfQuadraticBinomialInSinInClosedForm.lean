module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_07.StatedRules009To014Part2
public import OSR.Toolkit.Elliptic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.7: proofs (core v2 layout, docs/core-v2.md)

`∫ (a + b sin²(e + f x))^(±1/2) dx` for `a > 0`, with the parameter `m = -b/a`:
`a + b sin² φ = a (1 - m sin² φ)`.  Over ℂ the results are defined wherever the integrands are,
when `f ≠ 0`, and `a + b ≠ 0` for `EllipticF`.  Over ℝ this also needs `m ≤ 1` (`m < 1` for
`EllipticF`): for `m > 1` the results are real only on the interval around amplitude `0`. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F E : 𝕜 → 𝕜 → 𝕜} {DF DE : 𝕜 → 𝕜 → Prop}

theorem rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (R : EllipticRadicandLaws I P) (C : EllipticIntegralDerivativeLaws I F E DF DE)
    (rdE : EllipticEHeadHasItsMeaning I E DE)
    {cs : List Condition} (hsub : ∀ env, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → ∀ c ∈ rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedForm.conditions, ConditionHoldsWithPowers I P env c)
    (hm : ∀ env, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → EllipticEDefinedWhereIntegrandDefined I DE (-(env "b" * (env "a")⁻¹))) :
    AntiderivativeHoldsForAllExponents I P "x" cs rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedForm.body rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedForm.result := by
  intro env hcs t hF
  replace hm := hm env hcs
  replace hcs := hsub env hcs
  simp [rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, rdE.val, rdE.dom,
    K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f at *
  obtain ⟨ha, -, hf⟩ := hcs
  obtain ⟨ha1, ha0⟩ := R.pos _ ha
  have ha2 := R.root_ne_zero ha1 ha0
  obtain ⟨h3, h4⟩ := C.hasDerivAt_ellipticE_affine R (e := e) (f := f) (t := t) (g := fun v => e + f * v)
    (r := fun v => a + b * I.sin (e + f * v) ^ 2) hf ha hm (fun v => rfl)
    (fun v => by field_simp; ring) hF
  refine ⟨⟨⟨ha1, Or.inl hf⟩, Or.inl ha0, h3⟩,
    (h4.const_mul (I.root a 2 * f⁻¹)).congr_deriv ?_⟩
  field_simp

theorem rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedForm_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedForm.heads rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedForm .complex :=
  ⟨ellipticE_allHeadsHaveMeaning_complex, fun E hE => rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (EllipticRadicandLaws.complex E) (EllipticIntegralDerivativeLaws.complex E)
    (EllipticEHeadHasItsMeaning.complex hE)
    (fun _ h => h) (fun _ _ => ellipticEDefinedWhereIntegrandDefined_complex _)⟩

theorem rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedForm.heads rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedForm .complex := .of_off_all_cuts (by decide) rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedForm_holds_off_all_cuts

theorem rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormNondegenerate.heads rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormNondegenerate .real :=
  ⟨ellipticE_allHeadsHaveMeaning_real, fun E hE => rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (EllipticRadicandLaws.real E) (EllipticIntegralDerivativeLaws.real E)
    (EllipticEHeadHasItsMeaning.real hE)
    (cs := rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormNondegenerate.conditions) (fun _ h c hc => h c ((by simp [rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormNondegenerate, rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedForm] :
      ∀ c ∈ rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedForm.conditions, c ∈ rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormNondegenerate.conditions) c hc))
    (fun env h => by
      simp [rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormNondegenerate, ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real] at h
      refine ellipticEDefinedWhereIntegrandDefined_real ?_
      rw [← neg_mul, ← div_eq_mul_inv, div_le_one h.1]
      rcases h.2.2.2 with h | h <;> linarith)⟩

theorem rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormNondegenerate.heads rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedForm_holds_off_all_cuts.1, fun E hE env h => rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedForm_holds_off_all_cuts.2 E hE env fun c hc =>
    h c ((by simp [rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormNondegenerate, rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedForm] :
      ∀ c ∈ rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedForm.conditions, c ∈ rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormNondegenerate.conditions) c hc)⟩

theorem rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (R : EllipticRadicandLaws I P) (C : EllipticIntegralDerivativeLaws I F E DF DE)
    (rdF : EllipticFHeadHasItsMeaning I F DF)
    {cs : List Condition} (hsub : ∀ env, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → ∀ c ∈ rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedForm.conditions, ConditionHoldsWithPowers I P env c)
    (hm : ∀ env, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → EllipticFDefinedWhereIntegrandDefined I DF (-(env "b" * (env "a")⁻¹))) :
    AntiderivativeHoldsForAllExponents I P "x" cs rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedForm.body rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedForm.result := by
  intro env hcs t hF
  replace hm := hm env hcs
  replace hcs := hsub env hcs
  simp [rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, rdF.val, rdF.dom,
    K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f at *
  obtain ⟨ha, -, hf, -⟩ := hcs
  obtain ⟨ha1, ha0⟩ := R.pos _ ha
  have ha2 := R.root_ne_zero ha1 ha0
  obtain ⟨hF, hF0⟩ := hF
  replace hF0 : ∀ᶠ v in 𝓝 t, I.root (a + b * I.sin (e + f * v) ^ 2) 2 ≠ 0 :=
    hF0.mono fun v hv => K.ne_zero_of_ne_zero_or_powDefined_neg_one hv
  obtain ⟨h3, h4⟩ := C.hasDerivAt_ellipticF_affine R (e := e) (f := f) (t := t) (g := fun v => e + f * v)
    (r := fun v => a + b * I.sin (e + f * v) ^ 2) ha hm (fun v => rfl)
    (fun v => by field_simp; ring) hF hF0
  refine ⟨⟨⟨ha1, Or.inl ⟨ha2, hf⟩⟩, Or.inl ha0, h3⟩,
    (h4.const_mul (f⁻¹ * (I.root a 2)⁻¹)).congr_deriv ?_⟩
  have := hF0.self_of_nhds
  field_simp

theorem rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedForm_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedForm.heads rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedForm .complex :=
  ⟨ellipticF_allHeadsHaveMeaning_complex, fun E hE => rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (EllipticRadicandLaws.complex E) (EllipticIntegralDerivativeLaws.complex E)
    (EllipticFHeadHasItsMeaning.complex hE)
    (fun _ h => h) (fun env h => by
      simp [rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedForm, ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers] at h
      refine ellipticFDefinedWhereIntegrandDefined_complex fun h1 => h.2.2.2 ?_
      have h0 : env "a" ≠ 0 := ((EllipticRadicandLaws.complex E).pos _ h.1).2
      field_simp at h1
      linear_combination -h1)⟩

theorem rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedForm.heads rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedForm .complex := .of_off_all_cuts (by decide) rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedForm_holds_off_all_cuts

theorem rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedFormNondegenerate.heads rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedFormNondegenerate .real :=
  ⟨ellipticF_allHeadsHaveMeaning_real, fun E hE => rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (EllipticRadicandLaws.real E) (EllipticIntegralDerivativeLaws.real E)
    (EllipticFHeadHasItsMeaning.real hE)
    (cs := rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedFormNondegenerate.conditions) (fun _ h c hc => h c ((by simp [rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedFormNondegenerate, rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedForm] :
      ∀ c ∈ rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedForm.conditions, c ∈ rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedFormNondegenerate.conditions) c hc))
    (fun env h => by
      simp [rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedFormNondegenerate, ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real] at h
      refine ellipticFDefinedWhereIntegrandDefined_real ?_
      rw [← neg_mul, ← div_eq_mul_inv, div_lt_one h.1]
      linarith [h.2.2.2.2])⟩

theorem rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedFormNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedFormNondegenerate.heads rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedFormNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedForm_holds_off_all_cuts.1, fun E hE env h => rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedForm_holds_off_all_cuts.2 E hE env fun c hc =>
    h c ((by simp [rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedFormNondegenerate, rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedForm] :
      ∀ c ∈ rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedForm.conditions, c ∈ rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedFormNondegenerate.conditions) c hc)⟩

end

end OSR.Rubi
