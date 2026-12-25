module

public import OSR.Rubi.Chapter04.Section04_01_01_01.StatedRules023To032
public import OSR.Toolkit.Elliptic
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.1.1: proofs (core v2 layout, docs/core-v2.md)

The rules with `EllipticE` and `EllipticF`.  With `u = c + d x`,
`a + b sin u = (a + b) (1 - m sin² ((u - π/2)/2))` for `m = 2 b/(a + b)`, and
`a + b sin u = (a - b) (1 - m sin² ((u + π/2)/2))` for `m = -2 b/(a - b)`.  The proofs are
instances of `EllipticIntegralDerivativeLaws.affine_E` and `hasDerivAt_ellipticF_affine`.

Over ℂ the results are defined wherever the integrands are, when `d ≠ 0`.  Over ℝ this also needs
`m < 1`: for `m > 1` the integrand is real on one interval in each period, and RUBI's result is
real only on the one around amplitude `0`.  On the others it differs from a real antiderivative
by a complex constant.  `m = 2` in #7 and #8, which are therefore proved over ℂ only. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F E : 𝕜 → 𝕜 → 𝕜} {DF DE : 𝕜 → 𝕜 → Prop}

theorem rubi04_01_01_01Rule008SqrtSinClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (R : EllipticRadicandLaws I P) (C : EllipticIntegralDerivativeLaws I F E DF DE)
    (rdE : EllipticEHeadHasItsMeaning I E DE)
    (hm : EllipticEDefinedWhereIntegrandDefined I DE 2) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_01_01_01Rule008SqrtSinClosedForm.conditions rubi04_01_01_01Rule008SqrtSinClosedForm.body rubi04_01_01_01Rule008SqrtSinClosedForm.result := by
  intro env hcs t hF
  simp [rubi04_01_01_01Rule008SqrtSinClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, rdE.val, rdE.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "c" = c, env "d" = d at *
  have hd := hcs
  have h2 : (2 : 𝕜) ≠ 0 := R.two_ne
  obtain ⟨h3, h4⟩ := C.hasDerivAt_ellipticE_affine R (e := 2⁻¹ * (c + -(I.pi * 2⁻¹))) (f := 2⁻¹ * d) (t := t)
    (g := fun v => 2⁻¹ * (c + -(I.pi * 2⁻¹) + d * v)) (r := fun v => I.sin (c + d * v))
    (mul_ne_zero (inv_ne_zero h2) hd) R.one_pos hm (fun v => by ring) (fun v => by
    have := C.sin_sub (c + d * v)
    rw [show 2⁻¹ * (c + d * v - I.pi * 2⁻¹) = 2⁻¹ * (c + -(I.pi * 2⁻¹) + d * v) by ring] at this
    rw [this, one_mul]) hF
  refine ⟨⟨Or.inl hd, Or.inl h2, h3⟩, (h4.const_mul (2 * d⁻¹)).congr_deriv ?_⟩
  rw [R.root_one]
  field_simp

theorem rubi04_01_01_01Rule008SqrtSinClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule008SqrtSinClosedForm.heads rubi04_01_01_01Rule008SqrtSinClosedForm .complex :=
  ⟨ellipticE_allHeadsHaveMeaning_complex, fun E hE => rubi04_01_01_01Rule008SqrtSinClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (EllipticRadicandLaws.complex E) (EllipticIntegralDerivativeLaws.complex E)
    (EllipticEHeadHasItsMeaning.complex hE)
    (ellipticEDefinedWhereIntegrandDefined_complex 2)⟩

theorem rubi04_01_01_01Rule009OneOverSqrtSinClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (R : EllipticRadicandLaws I P) (C : EllipticIntegralDerivativeLaws I F E DF DE)
    (rdF : EllipticFHeadHasItsMeaning I F DF)
    (hm : EllipticFDefinedWhereIntegrandDefined I DF 2) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_01_01_01Rule009OneOverSqrtSinClosedForm.conditions rubi04_01_01_01Rule009OneOverSqrtSinClosedForm.body rubi04_01_01_01Rule009OneOverSqrtSinClosedForm.result := by
  intro env hcs t hF
  simp [rubi04_01_01_01Rule009OneOverSqrtSinClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, rdF.val, rdF.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "c" = c, env "d" = d at *
  have hd := hcs
  have h2 : (2 : 𝕜) ≠ 0 := R.two_ne
  obtain ⟨hF, hF0⟩ := hF
  have hF0 : ∀ᶠ v in 𝓝 t, I.root (I.sin (c + d * v)) 2 ≠ 0 := hF0.mono fun v hv => K.ne_zero_of_ne_zero_or_powDefined_neg_one hv
  obtain ⟨h3, h4⟩ := C.hasDerivAt_ellipticF_affine R (e := 2⁻¹ * (c + -(I.pi * 2⁻¹))) (f := 2⁻¹ * d) (t := t)
    (g := fun v => 2⁻¹ * (c + -(I.pi * 2⁻¹) + d * v)) (r := fun v => I.sin (c + d * v))
    R.one_pos hm (fun v => by ring) (fun v => by
    have := C.sin_sub (c + d * v)
    rw [show 2⁻¹ * (c + d * v - I.pi * 2⁻¹) = 2⁻¹ * (c + -(I.pi * 2⁻¹) + d * v) by ring] at this
    rw [this, one_mul]) hF hF0
  refine ⟨⟨Or.inl hd, Or.inl h2, h3⟩, (h4.const_mul (2 * d⁻¹)).congr_deriv ?_⟩
  rw [R.root_one]
  have := hF0.self_of_nhds
  field_simp

theorem rubi04_01_01_01Rule009OneOverSqrtSinClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule009OneOverSqrtSinClosedForm.heads rubi04_01_01_01Rule009OneOverSqrtSinClosedForm .complex :=
  ⟨ellipticF_allHeadsHaveMeaning_complex, fun E hE => rubi04_01_01_01Rule009OneOverSqrtSinClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (EllipticRadicandLaws.complex E) (EllipticIntegralDerivativeLaws.complex E)
    (EllipticFHeadHasItsMeaning.complex hE)
    (ellipticFDefinedWhereIntegrandDefined_complex (by norm_num))⟩

theorem rubi04_01_01_01Rule023SqrtOfLinearInSinClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (R : EllipticRadicandLaws I P) (C : EllipticIntegralDerivativeLaws I F E DF DE)
    (rdE : EllipticEHeadHasItsMeaning I E DE)
    {cs : List Condition} (hsub : ∀ env, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → ∀ c ∈ rubi04_01_01_01Rule023SqrtOfLinearInSinClosedForm.conditions, ConditionHoldsWithPowers I P env c)
    (hm : ∀ env, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → EllipticEDefinedWhereIntegrandDefined I DE (2 * env "b" * (env "a" + env "b")⁻¹)) :
    AntiderivativeHoldsForAllExponents I P "x" cs rubi04_01_01_01Rule023SqrtOfLinearInSinClosedForm.body rubi04_01_01_01Rule023SqrtOfLinearInSinClosedForm.result := by
  intro env hcs t hF
  replace hm := hm env hcs
  replace hcs := hsub env hcs
  simp [rubi04_01_01_01Rule023SqrtOfLinearInSinClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, rdE.val, rdE.dom,
    K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hab, hD, -, -, hd⟩ := hcs
  obtain ⟨hD1, hD0⟩ := R.pos _ hD
  have hD2 := R.root_ne_zero hD1 hD0
  have h2 : (2 : 𝕜) ≠ 0 := R.two_ne
  obtain ⟨h3, h4⟩ := C.hasDerivAt_ellipticE_affine R (e := 2⁻¹ * (c + -(I.pi * 2⁻¹))) (f := 2⁻¹ * d) (t := t)
    (g := fun v => 2⁻¹ * (c + -(I.pi * 2⁻¹) + d * v)) (r := fun v => a + b * I.sin (c + d * v))
    (mul_ne_zero (inv_ne_zero h2) hd) hD hm (fun v => by ring) (fun v => by
    have := C.sin_sub (c + d * v)
    rw [show 2⁻¹ * (c + d * v - I.pi * 2⁻¹) = 2⁻¹ * (c + -(I.pi * 2⁻¹) + d * v) by ring] at this
    rw [this]
    field_simp
    ring) hF
  refine ⟨⟨⟨hD1, Or.inl hd⟩, ⟨Or.inl h2, Or.inl hD0⟩, h3⟩,
    (h4.const_mul (2 * I.root (a + b) 2 * d⁻¹)).congr_deriv ?_⟩
  field_simp

theorem rubi04_01_01_01Rule023SqrtOfLinearInSinClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule023SqrtOfLinearInSinClosedForm.heads rubi04_01_01_01Rule023SqrtOfLinearInSinClosedForm .complex :=
  ⟨ellipticE_allHeadsHaveMeaning_complex, fun E hE => rubi04_01_01_01Rule023SqrtOfLinearInSinClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (EllipticRadicandLaws.complex E) (EllipticIntegralDerivativeLaws.complex E)
    (EllipticEHeadHasItsMeaning.complex hE)
    (fun _ h => h) (fun _ _ => ellipticEDefinedWhereIntegrandDefined_complex _)⟩

theorem rubi04_01_01_01Rule023SqrtOfLinearInSinClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule023SqrtOfLinearInSinClosedFormNondegenerate.heads rubi04_01_01_01Rule023SqrtOfLinearInSinClosedFormNondegenerate .real :=
  ⟨ellipticE_allHeadsHaveMeaning_real, fun E hE => rubi04_01_01_01Rule023SqrtOfLinearInSinClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (EllipticRadicandLaws.real E) (EllipticIntegralDerivativeLaws.real E)
    (EllipticEHeadHasItsMeaning.real hE)
    (cs := rubi04_01_01_01Rule023SqrtOfLinearInSinClosedFormNondegenerate.conditions) (fun _ h c hc => h c ((by simp [rubi04_01_01_01Rule023SqrtOfLinearInSinClosedFormNondegenerate, rubi04_01_01_01Rule023SqrtOfLinearInSinClosedForm] :
      ∀ c ∈ rubi04_01_01_01Rule023SqrtOfLinearInSinClosedForm.conditions, c ∈ rubi04_01_01_01Rule023SqrtOfLinearInSinClosedFormNondegenerate.conditions) c hc))
    (fun env h => by
      simp [rubi04_01_01_01Rule023SqrtOfLinearInSinClosedFormNondegenerate, ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real] at h
      refine ellipticEDefinedWhereIntegrandDefined_real ?_
      rw [← div_eq_mul_inv, div_le_one (by linarith [h.2.1])]
      linarith [h.2.2.2.2.2])⟩

theorem rubi04_01_01_01Rule023SqrtOfLinearInSinClosedFormNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule023SqrtOfLinearInSinClosedFormNondegenerate.heads rubi04_01_01_01Rule023SqrtOfLinearInSinClosedFormNondegenerate .complex :=
  ⟨rubi04_01_01_01Rule023SqrtOfLinearInSinClosedForm_holds_complex.1, fun E hE env h => rubi04_01_01_01Rule023SqrtOfLinearInSinClosedForm_holds_complex.2 E hE env fun c hc =>
    h c ((by simp [rubi04_01_01_01Rule023SqrtOfLinearInSinClosedFormNondegenerate, rubi04_01_01_01Rule023SqrtOfLinearInSinClosedForm] :
      ∀ c ∈ rubi04_01_01_01Rule023SqrtOfLinearInSinClosedForm.conditions, c ∈ rubi04_01_01_01Rule023SqrtOfLinearInSinClosedFormNondegenerate.conditions) c hc)⟩

theorem rubi04_01_01_01Rule024SqrtOfLinearInSinClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (R : EllipticRadicandLaws I P) (C : EllipticIntegralDerivativeLaws I F E DF DE)
    (rdE : EllipticEHeadHasItsMeaning I E DE)
    {cs : List Condition} (hsub : ∀ env, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → ∀ c ∈ rubi04_01_01_01Rule024SqrtOfLinearInSinClosedForm.conditions, ConditionHoldsWithPowers I P env c)
    (hm : ∀ env, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → EllipticEDefinedWhereIntegrandDefined I DE (-(2 * env "b" * (env "a" + -env "b")⁻¹))) :
    AntiderivativeHoldsForAllExponents I P "x" cs rubi04_01_01_01Rule024SqrtOfLinearInSinClosedForm.body rubi04_01_01_01Rule024SqrtOfLinearInSinClosedForm.result := by
  intro env hcs t hF
  replace hm := hm env hcs
  replace hcs := hsub env hcs
  simp [rubi04_01_01_01Rule024SqrtOfLinearInSinClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, rdE.val, rdE.dom,
    K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hab, hD, -, -, hd⟩ := hcs
  obtain ⟨hD1, hD0⟩ := R.pos _ hD
  have hD2 := R.root_ne_zero hD1 hD0
  have h2 : (2 : 𝕜) ≠ 0 := R.two_ne
  obtain ⟨h3, h4⟩ := C.hasDerivAt_ellipticE_affine R (e := 2⁻¹ * (c + I.pi * 2⁻¹)) (f := 2⁻¹ * d) (t := t)
    (g := fun v => 2⁻¹ * (c + I.pi * 2⁻¹ + d * v)) (r := fun v => a + b * I.sin (c + d * v))
    (mul_ne_zero (inv_ne_zero h2) hd) hD hm (fun v => by ring) (fun v => by
    have := C.sin_add (c + d * v)
    rw [show 2⁻¹ * (c + d * v + I.pi * 2⁻¹) = 2⁻¹ * (c + I.pi * 2⁻¹ + d * v) by ring] at this
    rw [this]
    field_simp
    ring) hF
  refine ⟨⟨⟨hD1, Or.inl hd⟩, ⟨Or.inl h2, Or.inl hD0⟩, h3⟩,
    (h4.const_mul (2 * I.root (a + -b) 2 * d⁻¹)).congr_deriv ?_⟩
  field_simp

theorem rubi04_01_01_01Rule024SqrtOfLinearInSinClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule024SqrtOfLinearInSinClosedForm.heads rubi04_01_01_01Rule024SqrtOfLinearInSinClosedForm .complex :=
  ⟨ellipticE_allHeadsHaveMeaning_complex, fun E hE => rubi04_01_01_01Rule024SqrtOfLinearInSinClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (EllipticRadicandLaws.complex E) (EllipticIntegralDerivativeLaws.complex E)
    (EllipticEHeadHasItsMeaning.complex hE)
    (fun _ h => h) (fun _ _ => ellipticEDefinedWhereIntegrandDefined_complex _)⟩

theorem rubi04_01_01_01Rule024SqrtOfLinearInSinClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule024SqrtOfLinearInSinClosedFormNondegenerate.heads rubi04_01_01_01Rule024SqrtOfLinearInSinClosedFormNondegenerate .real :=
  ⟨ellipticE_allHeadsHaveMeaning_real, fun E hE => rubi04_01_01_01Rule024SqrtOfLinearInSinClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (EllipticRadicandLaws.real E) (EllipticIntegralDerivativeLaws.real E)
    (EllipticEHeadHasItsMeaning.real hE)
    (cs := rubi04_01_01_01Rule024SqrtOfLinearInSinClosedFormNondegenerate.conditions) (fun _ h c hc => h c ((by simp [rubi04_01_01_01Rule024SqrtOfLinearInSinClosedFormNondegenerate, rubi04_01_01_01Rule024SqrtOfLinearInSinClosedForm] :
      ∀ c ∈ rubi04_01_01_01Rule024SqrtOfLinearInSinClosedForm.conditions, c ∈ rubi04_01_01_01Rule024SqrtOfLinearInSinClosedFormNondegenerate.conditions) c hc))
    (fun env h => by
      simp [rubi04_01_01_01Rule024SqrtOfLinearInSinClosedFormNondegenerate, ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real] at h
      refine ellipticEDefinedWhereIntegrandDefined_real ?_
      rw [← neg_mul]
      rw [← div_eq_mul_inv, div_le_one (by linarith [h.2.1])]
      linarith [h.2.2.2.2.2])⟩

theorem rubi04_01_01_01Rule024SqrtOfLinearInSinClosedFormNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule024SqrtOfLinearInSinClosedFormNondegenerate.heads rubi04_01_01_01Rule024SqrtOfLinearInSinClosedFormNondegenerate .complex :=
  ⟨rubi04_01_01_01Rule024SqrtOfLinearInSinClosedForm_holds_complex.1, fun E hE env h => rubi04_01_01_01Rule024SqrtOfLinearInSinClosedForm_holds_complex.2 E hE env fun c hc =>
    h c ((by simp [rubi04_01_01_01Rule024SqrtOfLinearInSinClosedFormNondegenerate, rubi04_01_01_01Rule024SqrtOfLinearInSinClosedForm] :
      ∀ c ∈ rubi04_01_01_01Rule024SqrtOfLinearInSinClosedForm.conditions, c ∈ rubi04_01_01_01Rule024SqrtOfLinearInSinClosedFormNondegenerate.conditions) c hc)⟩

theorem rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (R : EllipticRadicandLaws I P) (C : EllipticIntegralDerivativeLaws I F E DF DE)
    (rdF : EllipticFHeadHasItsMeaning I F DF)
    {cs : List Condition} (hsub : ∀ env, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → ∀ c ∈ rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedForm.conditions, ConditionHoldsWithPowers I P env c)
    (hm : ∀ env, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → EllipticFDefinedWhereIntegrandDefined I DF (2 * env "b" * (env "a" + env "b")⁻¹)) :
    AntiderivativeHoldsForAllExponents I P "x" cs rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedForm.body rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedForm.result := by
  intro env hcs t hF
  replace hm := hm env hcs
  replace hcs := hsub env hcs
  simp [rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, rdF.val, rdF.dom,
    K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hab, hD, -, -, hd⟩ := hcs
  obtain ⟨hD1, hD0⟩ := R.pos _ hD
  have hD2 := R.root_ne_zero hD1 hD0
  have h2 : (2 : 𝕜) ≠ 0 := R.two_ne
  obtain ⟨hF, hF0⟩ := hF
  have hF0 : ∀ᶠ v in 𝓝 t, I.root (a + b * I.sin (c + d * v)) 2 ≠ 0 := hF0.mono fun v hv => K.ne_zero_of_ne_zero_or_powDefined_neg_one hv
  obtain ⟨h3, h4⟩ := C.hasDerivAt_ellipticF_affine R (e := 2⁻¹ * (c + -(I.pi * 2⁻¹))) (f := 2⁻¹ * d) (t := t)
    (g := fun v => 2⁻¹ * (c + -(I.pi * 2⁻¹) + d * v)) (r := fun v => a + b * I.sin (c + d * v))
    hD hm (fun v => by ring) (fun v => by
    have := C.sin_sub (c + d * v)
    rw [show 2⁻¹ * (c + d * v - I.pi * 2⁻¹) = 2⁻¹ * (c + -(I.pi * 2⁻¹) + d * v) by ring] at this
    rw [this]
    field_simp
    ring) hF hF0
  refine ⟨⟨⟨hD1, Or.inl ⟨hd, hD2⟩⟩, ⟨Or.inl h2, Or.inl hD0⟩, h3⟩,
    (h4.const_mul (2 * ((I.root (a + b) 2)⁻¹ * d⁻¹))).congr_deriv ?_⟩
  have := hF0.self_of_nhds
  field_simp

theorem rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedForm.heads rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedForm .complex :=
  ⟨ellipticF_allHeadsHaveMeaning_complex, fun E hE => rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (EllipticRadicandLaws.complex E) (EllipticIntegralDerivativeLaws.complex E)
    (EllipticFHeadHasItsMeaning.complex hE)
    (fun _ h => h) (fun env h => by
      simp [rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedForm, ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, (PowerDerivativeLaws.complexWithHeads E).pow_two] at h
      refine ellipticFDefinedWhereIntegrandDefined_complex fun h1 => h.1 ?_
      have h0 : env "a" + env "b" ≠ 0 := ((EllipticRadicandLaws.complex E).pos _ h.2.1).2
      field_simp at h1
      linear_combination (-(env "a" + env "b")) * h1)⟩

theorem rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedFormNondegenerate.heads rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedFormNondegenerate .real :=
  ⟨ellipticF_allHeadsHaveMeaning_real, fun E hE => rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (EllipticRadicandLaws.real E) (EllipticIntegralDerivativeLaws.real E)
    (EllipticFHeadHasItsMeaning.real hE)
    (cs := rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedFormNondegenerate.conditions) (fun _ h c hc => h c ((by simp [rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedFormNondegenerate, rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedForm] :
      ∀ c ∈ rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedForm.conditions, c ∈ rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedFormNondegenerate.conditions) c hc))
    (fun env h => by
      simp [rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedFormNondegenerate, ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real] at h
      refine ellipticFDefinedWhereIntegrandDefined_real ?_
      rw [← div_eq_mul_inv, div_lt_one (by linarith [h.2.1])]
      linarith [h.2.2.2.2.2])⟩

theorem rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedFormNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedFormNondegenerate.heads rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedFormNondegenerate .complex :=
  ⟨rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedForm_holds_complex.1, fun E hE env h => rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedForm_holds_complex.2 E hE env fun c hc =>
    h c ((by simp [rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedFormNondegenerate, rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedForm] :
      ∀ c ∈ rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedForm.conditions, c ∈ rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedFormNondegenerate.conditions) c hc)⟩

theorem rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (R : EllipticRadicandLaws I P) (C : EllipticIntegralDerivativeLaws I F E DF DE)
    (rdF : EllipticFHeadHasItsMeaning I F DF)
    {cs : List Condition} (hsub : ∀ env, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → ∀ c ∈ rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedForm.conditions, ConditionHoldsWithPowers I P env c)
    (hm : ∀ env, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → EllipticFDefinedWhereIntegrandDefined I DF (-(2 * env "b" * (env "a" + -env "b")⁻¹))) :
    AntiderivativeHoldsForAllExponents I P "x" cs rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedForm.body rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedForm.result := by
  intro env hcs t hF
  replace hm := hm env hcs
  replace hcs := hsub env hcs
  simp [rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, rdF.val, rdF.dom,
    K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hab, hD, -, -, hd⟩ := hcs
  obtain ⟨hD1, hD0⟩ := R.pos _ hD
  have hD2 := R.root_ne_zero hD1 hD0
  have h2 : (2 : 𝕜) ≠ 0 := R.two_ne
  obtain ⟨hF, hF0⟩ := hF
  have hF0 : ∀ᶠ v in 𝓝 t, I.root (a + b * I.sin (c + d * v)) 2 ≠ 0 := hF0.mono fun v hv => K.ne_zero_of_ne_zero_or_powDefined_neg_one hv
  obtain ⟨h3, h4⟩ := C.hasDerivAt_ellipticF_affine R (e := 2⁻¹ * (c + I.pi * 2⁻¹)) (f := 2⁻¹ * d) (t := t)
    (g := fun v => 2⁻¹ * (c + I.pi * 2⁻¹ + d * v)) (r := fun v => a + b * I.sin (c + d * v))
    hD hm (fun v => by ring) (fun v => by
    have := C.sin_add (c + d * v)
    rw [show 2⁻¹ * (c + d * v + I.pi * 2⁻¹) = 2⁻¹ * (c + I.pi * 2⁻¹ + d * v) by ring] at this
    rw [this]
    field_simp
    ring) hF hF0
  refine ⟨⟨⟨hD1, Or.inl ⟨hd, hD2⟩⟩, ⟨Or.inl h2, Or.inl hD0⟩, h3⟩,
    (h4.const_mul (2 * ((I.root (a + -b) 2)⁻¹ * d⁻¹))).congr_deriv ?_⟩
  have := hF0.self_of_nhds
  field_simp

theorem rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedForm.heads rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedForm .complex :=
  ⟨ellipticF_allHeadsHaveMeaning_complex, fun E hE => rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (EllipticRadicandLaws.complex E) (EllipticIntegralDerivativeLaws.complex E)
    (EllipticFHeadHasItsMeaning.complex hE)
    (fun _ h => h) (fun env h => by
      simp [rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedForm, ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, (PowerDerivativeLaws.complexWithHeads E).pow_two] at h
      refine ellipticFDefinedWhereIntegrandDefined_complex fun h1 => h.1 ?_
      have h0 : env "a" + -env "b" ≠ 0 := ((EllipticRadicandLaws.complex E).pos _ h.2.1).2
      field_simp at h1
      linear_combination (-(env "a" + -env "b")) * h1)⟩

theorem rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedFormNondegenerate.heads rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedFormNondegenerate .real :=
  ⟨ellipticF_allHeadsHaveMeaning_real, fun E hE => rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (EllipticRadicandLaws.real E) (EllipticIntegralDerivativeLaws.real E)
    (EllipticFHeadHasItsMeaning.real hE)
    (cs := rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedFormNondegenerate.conditions) (fun _ h c hc => h c ((by simp [rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedFormNondegenerate, rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedForm] :
      ∀ c ∈ rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedForm.conditions, c ∈ rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedFormNondegenerate.conditions) c hc))
    (fun env h => by
      simp [rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedFormNondegenerate, ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real] at h
      refine ellipticFDefinedWhereIntegrandDefined_real ?_
      rw [← neg_mul]
      rw [← div_eq_mul_inv, div_lt_one (by linarith [h.2.1])]
      linarith [h.2.2.2.2.2])⟩

theorem rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedFormNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedFormNondegenerate.heads rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedFormNondegenerate .complex :=
  ⟨rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedForm_holds_complex.1, fun E hE env h => rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedForm_holds_complex.2 E hE env fun c hc =>
    h c ((by simp [rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedFormNondegenerate, rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedForm] :
      ∀ c ∈ rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedForm.conditions, c ∈ rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedFormNondegenerate.conditions) c hc)⟩

end

end OSR.Rubi
