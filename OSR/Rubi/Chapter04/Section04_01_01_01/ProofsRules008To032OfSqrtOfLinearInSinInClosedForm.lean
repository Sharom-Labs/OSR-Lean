module

public import OSR.Rubi.Chapter04.Section04_01_01_01.StatedRules023To032
public import OSR.Toolkit.Elliptic
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.RealRootSigns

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
by a complex constant. For #7 and #8, `m = 2`; the real variants restrict the amplitude
to the open interval `(-π/4, π/4)` without changing the closed form. -/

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

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private noncomputable def sineEllipticAmplitude (c d x : ℝ) : ℝ := 2⁻¹ * (c + -(Real.pi * 2⁻¹) + d * x)

private theorem cos_two_mul_eq_one_sub_sin_sq (x : ℝ) :
    Real.cos (2 * x) = 1 - 2 * Real.sin x ^ 2 := by
  rw [Real.cos_two_mul]
  nlinarith [Real.sin_sq_add_cos_sq x]

private theorem sineEllipticAmplitude_radicand (c d x : ℝ) :
    1 - 2 * Real.sin (sineEllipticAmplitude c d x) ^ 2 = Real.sin (c + d * x) := by
  rw [← cos_two_mul_eq_one_sub_sin_sq, show 2 * sineEllipticAmplitude c d x = c + d * x - Real.pi / 2 by
    unfold sineEllipticAmplitude; ring, Real.cos_sub_pi_div_two]

private theorem sineEllipticAmplitude_domain {c d x : ℝ}
    (h : |sineEllipticAmplitude c d x| < Real.pi / 4) :
    Heads.RealEllipticDomain (sineEllipticAmplitude c d x) 2 := by
  have hp := Real.pi_pos
  have h₁ := abs_lt.1 h
  refine Heads.realEllipticDomain_of_abs_le (by linarith [h₁.1]) (by linarith [h₁.2]) ?_
  rw [← cos_two_mul_eq_one_sub_sin_sq]
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [h₁.1], by linarith [h₁.2]⟩

private theorem sineEllipticAmplitude_hasDerivAt (c d t : ℝ) :
    HasDerivAt (sineEllipticAmplitude c d) (2⁻¹ * d) t := by
  unfold sineEllipticAmplitude
  convert ((((hasDerivAt_id' t).const_mul d).const_add (c + -(Real.pi * 2⁻¹))).const_mul 2⁻¹) using 1
  ring

/-- The original elliptic closed form, restricted to the real amplitude interval. -/
def rubi04_01_01_01Rule008SqrtSinClosedFormInRealEllipticDomain : CalculusRule := { rubi04_01_01_01Rule008SqrtSinClosedForm with
  id := "integration.rubi04_01_01_01Rule008SqrtSinClosedFormInRealEllipticDomain"
  offCutReal := [(.app2 .add
    (.app2 .mul (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.pow (.int 2) (.int (-1))))
    (.app2 .mul (.int (-1)) (.app1 .abs (.app2 .mul (.pow (.int 2) (.int (-1)))
      (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.const .pi))
        (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "d") (.var "x")))))))]
  description := "RUBI 4.1.1.1, with the amplitude in the real elliptic integral domain" }

/-- The same registered heads as the original rule. -/
noncomputable def rubi04_01_01_01Rule008SqrtSinClosedFormInRealEllipticDomain.heads : List HeadSemantics := rubi04_01_01_01Rule008SqrtSinClosedForm.heads

set_option maxHeartbeats 400000 in
private theorem rubi04_01_01_01Rule008SqrtSinClosedFormInRealEllipticDomain_cut (E : HeadInterpretation ℝ) :
    BranchCutsLeaveAPoint (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      "x" rubi04_01_01_01Rule008SqrtSinClosedFormInRealEllipticDomain.conditions rubi04_01_01_01Rule008SqrtSinClosedFormInRealEllipticDomain.body rubi04_01_01_01Rule008SqrtSinClosedFormInRealEllipticDomain.offCutReal := by
  intro env hcs _
  have L := InterpretationLaws.realWithHeads E
  have K := PowerDerivativeLaws.realWithHeads E
  have h := L.allConditionsHold_of_conditions hcs
  simp only [rubi04_01_01_01Rule008SqrtSinClosedFormInRealEllipticDomain] at h
  slope_values [rubi04_01_01_01Rule008SqrtSinClosedForm] at h
  let t := (Real.pi * 2⁻¹ - env "c") * (env "d")⁻¹
  have hφ : sineEllipticAmplitude (env "c") (env "d") t = 0 := by
    dsimp [sineEllipticAmplitude, t]
    field_simp
    ring
  have hp : ∀ᶠ w in 𝓝 t, |sineEllipticAmplitude (env "c") (env "d") w| < Real.pi / 4 := by
    refine ((sineEllipticAmplitude_hasDerivAt _ _ _).continuousAt.abs.eventually_lt continuousAt_const) ?_
    rw [hφ, abs_zero]; positivity
  have hm : (FieldInterpretation.real.withHeadInterpretation E).toInt? (-1 : ℝ) = some (-1) := by simp
  refine ⟨t, hp.mono fun w hw => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, ?_⟩⟩
  · have hs := (sineEllipticAmplitude_domain hw).pos
    rw [sineEllipticAmplitude_radicand] at hs
    have hroot := ((EllipticRadicandLaws.real E).pos _ hs).1
    simp only [rubi04_01_01_01Rule008SqrtSinClosedFormInRealEllipticDomain]
    slope_values [rubi04_01_01_01Rule008SqrtSinClosedForm]
    exact hroot
  · intro q hq
    obtain rfl := List.mem_singleton.1 hq
    slope_values [rubi04_01_01_01Rule008SqrtSinClosedFormInRealEllipticDomain]
    refine ⟨?_, ?_⟩
    · simp [hm]
      trivial
    · simp [K.pow_neg_one]
      change |sineEllipticAmplitude (env "c") (env "d") w| < Real.pi * 2⁻¹ * 2⁻¹
      linarith

set_option maxHeartbeats 400000 in
/-- Instance: `c = π/2` and `d = 1`, near `x = 0`. -/
theorem rubi04_01_01_01Rule008SqrtSinClosedFormInRealEllipticDomain_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule008SqrtSinClosedFormInRealEllipticDomain.heads rubi04_01_01_01Rule008SqrtSinClosedFormInRealEllipticDomain .real := by
  refine ⟨ellipticE_allHeadsHaveMeaning_real, fun E hE => ⟨rubi04_01_01_01Rule008SqrtSinClosedFormInRealEllipticDomain_cut E, ?_⟩⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi04_01_01_01Rule008SqrtSinClosedFormInRealEllipticDomain.conditions
    (undefinedOnBranchCutsOf rubi04_01_01_01Rule008SqrtSinClosedFormInRealEllipticDomain.body rubi04_01_01_01Rule008SqrtSinClosedFormInRealEllipticDomain.offCutReal) rubi04_01_01_01Rule008SqrtSinClosedFormInRealEllipticDomain.result
  intro env hcs t hF
  have K := PowerDerivativeLaws.realWithHeads E
  have R := EllipticRadicandLaws.real E
  have rd := EllipticEHeadHasItsMeaning.real hE
  have hcut := hF.mono fun w hw => ((definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 hw).2 _ (List.mem_singleton.2 rfl)
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  clear hF
  simp [rubi04_01_01_01Rule008SqrtSinClosedFormInRealEllipticDomain, rubi04_01_01_01Rule008SqrtSinClosedForm, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, ConditionHoldsWithPowers, rd.val, rd.dom, K.pow_neg_one] at hcs hcut ⊢
  generalize env "c" = c, env "d" = d at *
  have hD : ∀ᶠ w in 𝓝 t, Heads.RealEllipticDomain (sineEllipticAmplitude c d w) 2 := hcut.2.mono fun w hw => by
    apply sineEllipticAmplitude_domain
    change |sineEllipticAmplitude c d w| < Real.pi * 2⁻¹ * 2⁻¹ at hw
    linarith
  have D := HasDerivAt.comp t (Heads.hasDerivAt_realEllipticE _ 2)
    (sineEllipticAmplitude_hasDerivAt c d t)
  rw [sineEllipticAmplitude_radicand] at D
  refine ⟨⟨Or.inl hcs, hD.mono fun _ h => .inr h⟩,
    (D.const_mul (2 * d⁻¹)).congr_deriv ?_⟩
  rw [root_two_eq_sqrt_withHeadInterpretation]
  change _ = Real.sqrt (Real.sin (c + d * t))
  field_simp

/-- The original elliptic closed form, restricted to the real amplitude interval. -/
def rubi04_01_01_01Rule009OneOverSqrtSinClosedFormInRealEllipticDomain : CalculusRule := { rubi04_01_01_01Rule009OneOverSqrtSinClosedForm with
  id := "integration.rubi04_01_01_01Rule009OneOverSqrtSinClosedFormInRealEllipticDomain"
  offCutReal := [(.app2 .add
    (.app2 .mul (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.pow (.int 2) (.int (-1))))
    (.app2 .mul (.int (-1)) (.app1 .abs (.app2 .mul (.pow (.int 2) (.int (-1)))
      (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.const .pi))
        (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "d") (.var "x")))))))]
  description := "RUBI 4.1.1.1, with the amplitude in the real elliptic integral domain" }

/-- The same registered heads as the original rule. -/
noncomputable def rubi04_01_01_01Rule009OneOverSqrtSinClosedFormInRealEllipticDomain.heads : List HeadSemantics := rubi04_01_01_01Rule009OneOverSqrtSinClosedForm.heads

set_option maxHeartbeats 400000 in
private theorem rubi04_01_01_01Rule009OneOverSqrtSinClosedFormInRealEllipticDomain_cut (E : HeadInterpretation ℝ) :
    BranchCutsLeaveAPoint (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      "x" rubi04_01_01_01Rule009OneOverSqrtSinClosedFormInRealEllipticDomain.conditions rubi04_01_01_01Rule009OneOverSqrtSinClosedFormInRealEllipticDomain.body rubi04_01_01_01Rule009OneOverSqrtSinClosedFormInRealEllipticDomain.offCutReal := by
  intro env hcs _
  have L := InterpretationLaws.realWithHeads E
  have K := PowerDerivativeLaws.realWithHeads E
  have h := L.allConditionsHold_of_conditions hcs
  simp only [rubi04_01_01_01Rule009OneOverSqrtSinClosedFormInRealEllipticDomain] at h
  slope_values [rubi04_01_01_01Rule009OneOverSqrtSinClosedForm] at h
  let t := (Real.pi * 2⁻¹ - env "c") * (env "d")⁻¹
  have hφ : sineEllipticAmplitude (env "c") (env "d") t = 0 := by
    dsimp [sineEllipticAmplitude, t]
    field_simp
    ring
  have hp : ∀ᶠ w in 𝓝 t, |sineEllipticAmplitude (env "c") (env "d") w| < Real.pi / 4 := by
    refine ((sineEllipticAmplitude_hasDerivAt _ _ _).continuousAt.abs.eventually_lt continuousAt_const) ?_
    rw [hφ, abs_zero]; positivity
  have hm : (FieldInterpretation.real.withHeadInterpretation E).toInt? (-1 : ℝ) = some (-1) := by simp
  refine ⟨t, hp.mono fun w hw => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, ?_⟩⟩
  · have hs := (sineEllipticAmplitude_domain hw).pos
    rw [sineEllipticAmplitude_radicand] at hs
    have hroot := ((EllipticRadicandLaws.real E).pos _ hs).1
    have hroot0 : Real.sqrt (Real.sin (env "c" + env "d" * w)) ≠ 0 := (Real.sqrt_pos.2 hs).ne'
    simp only [rubi04_01_01_01Rule009OneOverSqrtSinClosedFormInRealEllipticDomain]
    slope_values [rubi04_01_01_01Rule009OneOverSqrtSinClosedForm]
    exact ⟨hroot, .inl ⟨-1, hm, fun _ => hroot0⟩⟩
  · intro q hq
    obtain rfl := List.mem_singleton.1 hq
    slope_values [rubi04_01_01_01Rule009OneOverSqrtSinClosedFormInRealEllipticDomain]
    refine ⟨?_, ?_⟩
    · simp [hm]
      trivial
    · simp [K.pow_neg_one]
      change |sineEllipticAmplitude (env "c") (env "d") w| < Real.pi * 2⁻¹ * 2⁻¹
      linarith

set_option maxHeartbeats 400000 in
/-- Instance: `c = π/2` and `d = 1`, near `x = 0`. -/
theorem rubi04_01_01_01Rule009OneOverSqrtSinClosedFormInRealEllipticDomain_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule009OneOverSqrtSinClosedFormInRealEllipticDomain.heads rubi04_01_01_01Rule009OneOverSqrtSinClosedFormInRealEllipticDomain .real := by
  refine ⟨ellipticF_allHeadsHaveMeaning_real, fun E hE => ⟨rubi04_01_01_01Rule009OneOverSqrtSinClosedFormInRealEllipticDomain_cut E, ?_⟩⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi04_01_01_01Rule009OneOverSqrtSinClosedFormInRealEllipticDomain.conditions
    (undefinedOnBranchCutsOf rubi04_01_01_01Rule009OneOverSqrtSinClosedFormInRealEllipticDomain.body rubi04_01_01_01Rule009OneOverSqrtSinClosedFormInRealEllipticDomain.offCutReal) rubi04_01_01_01Rule009OneOverSqrtSinClosedFormInRealEllipticDomain.result
  intro env hcs t hF
  have K := PowerDerivativeLaws.realWithHeads E
  have R := EllipticRadicandLaws.real E
  have rd := EllipticFHeadHasItsMeaning.real hE
  have hcut := hF.mono fun w hw => ((definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 hw).2 _ (List.mem_singleton.2 rfl)
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  clear hF
  simp [rubi04_01_01_01Rule009OneOverSqrtSinClosedFormInRealEllipticDomain, rubi04_01_01_01Rule009OneOverSqrtSinClosedForm, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, ConditionHoldsWithPowers, rd.val, rd.dom, K.pow_neg_one] at hcs hcut ⊢
  generalize env "c" = c, env "d" = d at *
  have hD : ∀ᶠ w in 𝓝 t, Heads.RealEllipticDomain (sineEllipticAmplitude c d w) 2 := hcut.2.mono fun w hw => by
    apply sineEllipticAmplitude_domain
    change |sineEllipticAmplitude c d w| < Real.pi * 2⁻¹ * 2⁻¹ at hw
    linarith
  have D := HasDerivAt.comp t (Heads.hasDerivAt_realEllipticF hD.self_of_nhds)
    (sineEllipticAmplitude_hasDerivAt c d t)
  rw [sineEllipticAmplitude_radicand] at D
  refine ⟨⟨Or.inl hcs, hD⟩,
    (D.const_mul (2 * d⁻¹)).congr_deriv ?_⟩
  rw [root_two_eq_sqrt_withHeadInterpretation]
  change _ = (Real.sqrt (Real.sin (c + d * t)))⁻¹
  field_simp

end

end OSR.Rubi
