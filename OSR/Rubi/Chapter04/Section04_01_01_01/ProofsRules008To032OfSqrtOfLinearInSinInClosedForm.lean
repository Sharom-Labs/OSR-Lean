module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_01.StatedRules023To032
public import OSR.Toolkit.Elliptic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter04.Section04_01_01_01.ProofsLinearSineAtAForbiddenEllipticPath
import OSR.Rubi.Stated.Common
import OSR.Toolkit.EllipticReal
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
by a complex constant. For #7 and #8, `m = 2`; the real variants reduce the amplitude modulo π to cover every positive sine arch. -/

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

theorem rubi04_01_01_01Rule008SqrtSinClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule008SqrtSinClosedForm.heads rubi04_01_01_01Rule008SqrtSinClosedForm .complex := .of_off_all_cuts (by decide) <|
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

theorem rubi04_01_01_01Rule009OneOverSqrtSinClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule009OneOverSqrtSinClosedForm.heads rubi04_01_01_01Rule009OneOverSqrtSinClosedForm .complex := .of_off_all_cuts (by decide) <|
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

theorem rubi04_01_01_01Rule023SqrtOfLinearInSinClosedForm_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_01_01_01Rule023SqrtOfLinearInSinClosedForm.heads rubi04_01_01_01Rule023SqrtOfLinearInSinClosedForm .complex :=
  ⟨ellipticE_allHeadsHaveMeaning_complex, fun E hE => rubi04_01_01_01Rule023SqrtOfLinearInSinClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (EllipticRadicandLaws.complex E) (EllipticIntegralDerivativeLaws.complex E)
    (EllipticEHeadHasItsMeaning.complex hE)
    (fun _ h => h) (fun _ _ => ellipticEDefinedWhereIntegrandDefined_complex _)⟩

theorem rubi04_01_01_01Rule023SqrtOfLinearInSinClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule023SqrtOfLinearInSinClosedForm.heads rubi04_01_01_01Rule023SqrtOfLinearInSinClosedForm .complex := .of_off_all_cuts (by decide) rubi04_01_01_01Rule023SqrtOfLinearInSinClosedForm_holds_off_all_cuts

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
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule023SqrtOfLinearInSinClosedFormNondegenerate.heads rubi04_01_01_01Rule023SqrtOfLinearInSinClosedFormNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨rubi04_01_01_01Rule023SqrtOfLinearInSinClosedForm_holds_off_all_cuts.1, fun E hE env h => rubi04_01_01_01Rule023SqrtOfLinearInSinClosedForm_holds_off_all_cuts.2 E hE env fun c hc =>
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

theorem rubi04_01_01_01Rule024SqrtOfLinearInSinClosedForm_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_01_01_01Rule024SqrtOfLinearInSinClosedForm.heads rubi04_01_01_01Rule024SqrtOfLinearInSinClosedForm .complex :=
  ⟨ellipticE_allHeadsHaveMeaning_complex, fun E hE => rubi04_01_01_01Rule024SqrtOfLinearInSinClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (EllipticRadicandLaws.complex E) (EllipticIntegralDerivativeLaws.complex E)
    (EllipticEHeadHasItsMeaning.complex hE)
    (fun _ h => h) (fun _ _ => ellipticEDefinedWhereIntegrandDefined_complex _)⟩

theorem rubi04_01_01_01Rule024SqrtOfLinearInSinClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule024SqrtOfLinearInSinClosedForm.heads rubi04_01_01_01Rule024SqrtOfLinearInSinClosedForm .complex := .of_off_all_cuts (by decide) rubi04_01_01_01Rule024SqrtOfLinearInSinClosedForm_holds_off_all_cuts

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
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule024SqrtOfLinearInSinClosedFormNondegenerate.heads rubi04_01_01_01Rule024SqrtOfLinearInSinClosedFormNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨rubi04_01_01_01Rule024SqrtOfLinearInSinClosedForm_holds_off_all_cuts.1, fun E hE env h => rubi04_01_01_01Rule024SqrtOfLinearInSinClosedForm_holds_off_all_cuts.2 E hE env fun c hc =>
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

theorem rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedForm_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedForm.heads rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedForm .complex :=
  ⟨ellipticF_allHeadsHaveMeaning_complex, fun E hE => rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (EllipticRadicandLaws.complex E) (EllipticIntegralDerivativeLaws.complex E)
    (EllipticFHeadHasItsMeaning.complex hE)
    (fun _ h => h) (fun env h => by
      simp [rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedForm, ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, (PowerDerivativeLaws.complexWithHeads E).pow_two] at h
      refine ellipticFDefinedWhereIntegrandDefined_complex fun h1 => h.1 ?_
      have h0 : env "a" + env "b" ≠ 0 := ((EllipticRadicandLaws.complex E).pos _ h.2.1).2
      field_simp at h1
      linear_combination (-(env "a" + env "b")) * h1)⟩

theorem rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedForm.heads rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedForm .complex := .of_off_all_cuts (by decide) rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedForm_holds_off_all_cuts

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
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedFormNondegenerate.heads rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedFormNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedForm_holds_off_all_cuts.1, fun E hE env h => rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedForm_holds_off_all_cuts.2 E hE env fun c hc =>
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

theorem rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedForm_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedForm.heads rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedForm .complex :=
  ⟨ellipticF_allHeadsHaveMeaning_complex, fun E hE => rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (EllipticRadicandLaws.complex E) (EllipticIntegralDerivativeLaws.complex E)
    (EllipticFHeadHasItsMeaning.complex hE)
    (fun _ h => h) (fun env h => by
      simp [rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedForm, ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, (PowerDerivativeLaws.complexWithHeads E).pow_two] at h
      refine ellipticFDefinedWhereIntegrandDefined_complex fun h1 => h.1 ?_
      have h0 : env "a" + -env "b" ≠ 0 := ((EllipticRadicandLaws.complex E).pos _ h.2.1).2
      field_simp at h1
      linear_combination (-(env "a" + -env "b")) * h1)⟩

theorem rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedForm.heads rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedForm .complex := .of_off_all_cuts (by decide) rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedForm_holds_off_all_cuts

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
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedFormNondegenerate.heads rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedFormNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedForm_holds_off_all_cuts.1, fun E hE env h => rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedForm_holds_off_all_cuts.2 E hE env fun c hc =>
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

private theorem sineEllipticAmplitude_hasDerivAt (c d t : ℝ) :
    HasDerivAt (sineEllipticAmplitude c d) (2⁻¹ * d) t := by
  unfold sineEllipticAmplitude
  convert ((((hasDerivAt_id' t).const_mul d).const_add (c + -(Real.pi * 2⁻¹))).const_mul 2⁻¹) using 1
  ring

private theorem sineEllipticAmplitude_cos_ne {c d w : ℝ} (h : 0 < Real.sin (c + d * w)) :
    Real.cos (sineEllipticAmplitude c d w) ≠ 0 := by
  rw [← sineEllipticAmplitude_radicand, ← cos_two_mul_eq_one_sub_sin_sq, Real.cos_two_mul] at h
  intro hz
  norm_num [hz] at h

private noncomputable def reducedSineEllipticAmplitude (c d w : ℝ) : ℝ :=
  Real.arctan (Real.tan (sineEllipticAmplitude c d w))

private theorem reducedSineEllipticAmplitude_radicand {c d w : ℝ}
    (hc : Real.cos (sineEllipticAmplitude c d w) ≠ 0) :
    1 - 2 * Real.sin (reducedSineEllipticAmplitude c d w) ^ 2 = Real.sin (c + d * w) := by
  let φ := sineEllipticAmplitude c d w
  let ψ := reducedSineEllipticAmplitude c d w
  have ht : Real.tan ψ = Real.tan φ := Real.tan_arctan _
  have hψ : Real.cos ψ ≠ 0 := Real.cos_arctan_pos _ |>.ne'
  have A := Real.one_add_tan_sq_mul_cos_sq_eq_one hψ
  have B := Real.one_add_tan_sq_mul_cos_sq_eq_one hc
  rw [ht] at A
  have he : Real.cos ψ ^ 2 = Real.cos φ ^ 2 :=
    mul_left_cancel₀ (by positivity : (1 + Real.tan φ ^ 2 : ℝ) ≠ 0) (A.trans B.symm)
  change 1 - 2 * Real.sin ψ ^ 2 = Real.sin (c + d * w)
  rw [← sineEllipticAmplitude_radicand c d w]
  change 1 - 2 * Real.sin ψ ^ 2 = 1 - 2 * Real.sin φ ^ 2
  linear_combination -2 * (Real.sin_sq_add_cos_sq ψ - Real.sin_sq_add_cos_sq φ - he)

private theorem reducedSineEllipticAmplitude_domain {c d w : ℝ}
    (h : 0 < Real.sin (c + d * w)) : Heads.RealEllipticDomain (reducedSineEllipticAmplitude c d w) 2 := by
  refine Heads.realEllipticDomain_of_abs_le (Real.neg_pi_div_two_lt_arctan _).le (Real.arctan_lt_pi_div_two _).le ?_
  rwa [reducedSineEllipticAmplitude_radicand (sineEllipticAmplitude_cos_ne h)]

private theorem reducedSineEllipticAmplitude_hasDerivAt {c d t : ℝ}
    (hc : Real.cos (sineEllipticAmplitude c d t) ≠ 0) :
    HasDerivAt (reducedSineEllipticAmplitude c d) (2⁻¹ * d) t := by
  have hd := (Real.hasDerivAt_tan hc).comp t (sineEllipticAmplitude_hasDerivAt c d t)
  refine ((Real.hasDerivAt_arctan _).comp t hd).congr_deriv ?_
  simp only [one_div, Function.comp_apply]
  rw [← mul_assoc, ← mul_inv, Real.one_add_tan_sq_mul_cos_sq_eq_one hc, inv_one, one_mul]

private theorem sine_pos_of_defined_near {c d t : ℝ} (hd : d ≠ 0)
    (h : ∀ᶠ w in 𝓝 t, 0 ≤ Real.sin (c + d * w)) : ∀ᶠ w in 𝓝 t, 0 < Real.sin (c + d * w) := by
  have hphase : HasDerivAt (fun w : ℝ => c + d * w) d t :=
    (((hasDerivAt_id' t).const_mul d).const_add c).congr_deriv (mul_one d)
  have hs := (Real.hasDerivAt_sin (c + d * t)).comp t hphase
  have hpos : 0 < Real.sin (c + d * t) := by
    refine lt_of_le_of_ne h.self_of_nhds fun hz => ?_
    have hc : Real.cos (c + d * t) ≠ 0 := by
      intro hzero
      have he := Real.sin_sq_add_cos_sq (c + d * t)
      rw [← hz, hzero] at he
      norm_num at he
    exact (pos_of_eventually_nonneg_of_hasDerivAt_ne_zero hs (mul_ne_zero hc hd) h).ne' hz.symm
  exact continuousAt_const.eventually_lt hs.continuousAt hpos

/-- Reduce the elliptic amplitude modulo π with `arctan(tan(φ))`. -/
def rubi04_01_01_01Rule008SqrtSinClosedFormWithReducedAmplitude : CalculusRule := { rubi04_01_01_01Rule008SqrtSinClosedForm with
  id := "integration.rubi04_01_01_01Rule008SqrtSinClosedFormWithReducedAmplitude"
  result := (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "d") (.int (-1)))) (.head ⟨"rubi1", "EllipticE"⟩ (.args [(.app1 .arctan (.app1 .tan (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.const .pi)) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "d") (.var "x")))))), (.int 2)])))
  description := "RUBI 4.1.1.1 #7, with the amplitude reduced modulo pi" }

/-- The same registered heads as the original rule. -/
noncomputable def rubi04_01_01_01Rule008SqrtSinClosedFormWithReducedAmplitude.heads : List HeadSemantics := rubi04_01_01_01Rule008SqrtSinClosedForm.heads

set_option maxHeartbeats 400000 in
/-- Instance: `c = π/2` and `d = 1`, near `x = 2π`, outside the principal amplitude interval of the printed rule. -/
theorem rubi04_01_01_01Rule008SqrtSinClosedFormWithReducedAmplitude_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule008SqrtSinClosedFormWithReducedAmplitude.heads rubi04_01_01_01Rule008SqrtSinClosedFormWithReducedAmplitude .real := by
  refine ⟨ellipticE_allHeadsHaveMeaning_real, fun E hE => ?_⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi04_01_01_01Rule008SqrtSinClosedFormWithReducedAmplitude.conditions rubi04_01_01_01Rule008SqrtSinClosedFormWithReducedAmplitude.body rubi04_01_01_01Rule008SqrtSinClosedFormWithReducedAmplitude.result
  intro env hcs t hF
  have K := PowerDerivativeLaws.realWithHeads E
  have rd := EllipticEHeadHasItsMeaning.real hE
  simp [rubi04_01_01_01Rule008SqrtSinClosedFormWithReducedAmplitude, rubi04_01_01_01Rule008SqrtSinClosedForm, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, ConditionHoldsWithPowers, rd.val, rd.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "c" = c, env "d" = d at *
  have h0 : ∀ᶠ w in 𝓝 t, 0 ≤ Real.sin (c + d * w) := hF.mono fun _ h => (RealCounterexample.real_rootDefined_iff _).1 h
  have hP := sine_pos_of_defined_near hcs h0
  have hC := hP.mono fun _ h => sineEllipticAmplitude_cos_ne h
  have hD := hP.mono fun _ h => reducedSineEllipticAmplitude_domain h
  have D := HasDerivAt.comp t (Heads.hasDerivAt_realEllipticE _ 2)
    (reducedSineEllipticAmplitude_hasDerivAt hC.self_of_nhds)
  rw [reducedSineEllipticAmplitude_radicand hC.self_of_nhds] at D
  refine ⟨⟨Or.inl hcs, ⟨hC, .of_forall fun _ => trivial⟩, hD.mono fun _ h => .inr h⟩,
    (D.const_mul (2 * d⁻¹)).congr_deriv ?_⟩
  rw [root_two_eq_sqrt_withHeadInterpretation]
  change _ = Real.sqrt (Real.sin (c + d * t))
  field_simp

/-- Reduce the elliptic amplitude modulo π with `arctan(tan(φ))`. -/
def rubi04_01_01_01Rule009OneOverSqrtSinClosedFormWithReducedAmplitude : CalculusRule := { rubi04_01_01_01Rule009OneOverSqrtSinClosedForm with
  id := "integration.rubi04_01_01_01Rule009OneOverSqrtSinClosedFormWithReducedAmplitude"
  result := (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "d") (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arctan (.app1 .tan (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.const .pi)) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "d") (.var "x")))))), (.int 2)])))
  description := "RUBI 4.1.1.1 #8, with the amplitude reduced modulo pi" }

/-- The same registered heads as the original rule. -/
noncomputable def rubi04_01_01_01Rule009OneOverSqrtSinClosedFormWithReducedAmplitude.heads : List HeadSemantics := rubi04_01_01_01Rule009OneOverSqrtSinClosedForm.heads

set_option maxHeartbeats 400000 in
/-- Instance: `c = π/2` and `d = 1`, near `x = 2π`, outside the principal amplitude interval of the printed rule. -/
theorem rubi04_01_01_01Rule009OneOverSqrtSinClosedFormWithReducedAmplitude_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule009OneOverSqrtSinClosedFormWithReducedAmplitude.heads rubi04_01_01_01Rule009OneOverSqrtSinClosedFormWithReducedAmplitude .real := by
  refine ⟨ellipticF_allHeadsHaveMeaning_real, fun E hE => ?_⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi04_01_01_01Rule009OneOverSqrtSinClosedFormWithReducedAmplitude.conditions rubi04_01_01_01Rule009OneOverSqrtSinClosedFormWithReducedAmplitude.body rubi04_01_01_01Rule009OneOverSqrtSinClosedFormWithReducedAmplitude.result
  intro env hcs t hF
  have K := PowerDerivativeLaws.realWithHeads E
  have rd := EllipticFHeadHasItsMeaning.real hE
  simp [rubi04_01_01_01Rule009OneOverSqrtSinClosedFormWithReducedAmplitude, rubi04_01_01_01Rule009OneOverSqrtSinClosedForm, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, ConditionHoldsWithPowers, rd.val, rd.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "c" = c, env "d" = d at *
  have h0 : ∀ᶠ w in 𝓝 t, 0 ≤ Real.sin (c + d * w) := hF.1.mono fun _ h => (RealCounterexample.real_rootDefined_iff _).1 h
  have hP := sine_pos_of_defined_near hcs h0
  have hC := hP.mono fun _ h => sineEllipticAmplitude_cos_ne h
  have hD := hP.mono fun _ h => reducedSineEllipticAmplitude_domain h
  have D := HasDerivAt.comp t (Heads.hasDerivAt_realEllipticF hD.self_of_nhds)
    (reducedSineEllipticAmplitude_hasDerivAt hC.self_of_nhds)
  rw [reducedSineEllipticAmplitude_radicand hC.self_of_nhds] at D
  refine ⟨⟨Or.inl hcs, ⟨hC, .of_forall fun _ => trivial⟩, hD⟩,
    (D.const_mul (2 * d⁻¹)).congr_deriv ?_⟩
  rw [root_two_eq_sqrt_withHeadInterpretation]
  change _ = (Real.sqrt (Real.sin (c + d * t)))⁻¹
  field_simp

end

/-- At `a=1`, `b=2` and phase `5π/2`, the real elliptic path crosses a negative radicand although the source is positive. -/
theorem rubi04_01_01_01Rule023SqrtOfLinearInSinClosedForm_not_holds_real :
    ¬ rubi04_01_01_01Rule023SqrtOfLinearInSinClosedForm.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule023SqrtOfLinearInSinClosedForm.heads .real :=
  rubi04_01_01_01Rule023SqrtOfLinearInSinClosedForm_path_counterexample

/-- At `a=1`, `b=2` and phase `5π/2`, the real elliptic path crosses a negative radicand although the source is positive. -/
theorem rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedForm_not_holds_real :
    ¬ rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedForm.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedForm.heads .real :=
  rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedForm_path_counterexample

end OSR.Rubi
