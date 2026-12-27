module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_03.StatedRules008To052
public import OSR.Toolkit.Elliptic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.3: proofs (core v2 layout, docs/core-v2.md)

`∫ (a + b x²)^(±1/2) (c + d x²)^(-1/2) dx` for `c > 0` and `d/c < 0`.  With `y = √(-d/c) x`,
`c + d x² = c (1 - y²)`.  The results with `arcsin y` use `a + b x² = a (1 - m y²)`,
`m = b c/(a d)`, for `a > 0`; those with `arccos y` use `a + b x² = (a - b c/d) (1 - m (1 - y²))`,
`m = b c/(b c - a d)`, for `a - b c/d > 0`.

The results with `arccos` are not real at amplitudes beyond `π/2` for `m > 1`, which is `a < 0`, so
these rules are proved over ℝ only with a condition on `a` added.  Those proofs, and the one of the
rule with `EllipticF` over ℂ, are in `Proofs6`. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F E : 𝕜 → 𝕜 → 𝕜} {DF DE : 𝕜 → 𝕜 → Prop}

theorem rubi01_01_02_03Rule045OneOverTwoSqrtsOfQuadraticBinomialClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (R : EllipticRadicandLaws I P) (C : EllipticIntegralDerivativeLaws I F E DF DE)
    (rdF : EllipticFHeadHasItsMeaning I F DF) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_02_03Rule045OneOverTwoSqrtsOfQuadraticBinomialClosedForm.conditions rubi01_01_02_03Rule045OneOverTwoSqrtsOfQuadraticBinomialClosedForm.body rubi01_01_02_03Rule045OneOverTwoSqrtsOfQuadraticBinomialClosedForm.result := by
  intro env hcs t hF
  simp [rubi01_01_02_03Rule045OneOverTwoSqrtsOfQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, rdF.val, rdF.dom,
    K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨⟨⟨-, hk1⟩, hq0⟩, hc, ha⟩ := hcs
  have hk0 : -(d * c⁻¹) ≠ 0 := fun h =>
    hq0 (pow_eq_zero_iff two_ne_zero |>.1 (by rw [R.sq _ hk1, h]))
  have hq2 := R.sq _ hk1
  have hd0 : d ≠ 0 := fun h => hk0 (by simp [h])
  generalize I.root (-(d * c⁻¹)) 2 = q at *
  obtain ⟨hc1, hc0⟩ := R.pos _ hc
  have hc2 := R.root_ne_zero hc1 hc0
  obtain ⟨ha1, ha0⟩ := R.pos _ ha
  have ha2 := R.root_ne_zero ha1 ha0
  have hr : ∀ v, c + d * v ^ 2 = c * (1 - (q * v) ^ 2) := fun v => by
    rw [mul_pow, hq2]; field_simp; ring
  have hs : ∀ v, a + b * v ^ 2 = a * (1 - (b * c * (d⁻¹ * a⁻¹)) * (q * v) ^ 2) := fun v => by
    rw [mul_pow, hq2]; field_simp; ring
  obtain ⟨⟨h2, h1⟩, h0⟩ := hF
  have n1 : ∀ᶠ v in 𝓝 t, I.root (c + d * v ^ 2) 2 ≠ 0 :=
    h0.mono fun v hv => right_ne_zero_of_mul (K.ne_zero_of_ne_zero_or_powDefined_neg_one (by simpa using hv))
  have n2 : ∀ᶠ v in 𝓝 t, I.root (a + b * v ^ 2) 2 ≠ 0 :=
    h0.mono fun v hv => left_ne_zero_of_mul (K.ne_zero_of_ne_zero_or_powDefined_neg_one (by simpa using hv))
  obtain ⟨g1, g2, g3⟩ := C.hasDerivAt_ellipticF_of_scaled_arcsin R (t := t) (r := fun v => c + d * v ^ 2) (s := fun v => a + b * v ^ 2)
    hc ha hr hs h1 n1 h2 n2
  refine ⟨⟨⟨⟨⟨ha1, hc1⟩, Or.inl hc0, hk1⟩, Or.inl ⟨⟨ha2, hc2⟩, hq0⟩⟩,
    ⟨⟨⟨Or.inl hc0, hk1⟩, g1⟩, Or.inl ⟨ha0, hd0⟩⟩, g2⟩,
    (g3.const_mul (q⁻¹ * ((I.root c 2)⁻¹ * (I.root a 2)⁻¹))).congr_deriv ?_⟩
  have := n2.self_of_nhds
  have := n1.self_of_nhds
  generalize I.root a 2 = A at *
  field_simp

theorem rubi01_01_02_03Rule045OneOverTwoSqrtsOfQuadraticBinomialClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule045OneOverTwoSqrtsOfQuadraticBinomialClosedForm.heads rubi01_01_02_03Rule045OneOverTwoSqrtsOfQuadraticBinomialClosedForm .real :=
  ⟨ellipticF_allHeadsHaveMeaning_real, fun E hE => rubi01_01_02_03Rule045OneOverTwoSqrtsOfQuadraticBinomialClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (EllipticRadicandLaws.real E) (EllipticIntegralDerivativeLaws.real E)
    (EllipticFHeadHasItsMeaning.real hE)⟩

theorem rubi01_01_02_03Rule045OneOverTwoSqrtsOfQuadraticBinomialClosedForm_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_02_03Rule045OneOverTwoSqrtsOfQuadraticBinomialClosedForm.heads rubi01_01_02_03Rule045OneOverTwoSqrtsOfQuadraticBinomialClosedForm .complex :=
  ⟨ellipticF_allHeadsHaveMeaning_complex, fun E hE => rubi01_01_02_03Rule045OneOverTwoSqrtsOfQuadraticBinomialClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (EllipticRadicandLaws.complex E) (EllipticIntegralDerivativeLaws.complex E)
    (EllipticFHeadHasItsMeaning.complex hE)⟩

theorem rubi01_01_02_03Rule051SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (R : EllipticRadicandLaws I P) (C : EllipticIntegralDerivativeLaws I F E DF DE)
    (rdE : EllipticEHeadHasItsMeaning I E DE)
    [CompleteSpace 𝕜] :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_02_03Rule051SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.conditions rubi01_01_02_03Rule051SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.body rubi01_01_02_03Rule051SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.result := by
  intro env hcs t hF
  simp [rubi01_01_02_03Rule051SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, rdE.val, rdE.dom,
    K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨⟨⟨-, hk1⟩, hq0⟩, hc, ha⟩ := hcs
  have hk0 : -(d * c⁻¹) ≠ 0 := fun h =>
    hq0 (pow_eq_zero_iff two_ne_zero |>.1 (by rw [R.sq _ hk1, h]))
  have hq2 := R.sq _ hk1
  have hd0 : d ≠ 0 := fun h => hk0 (by simp [h])
  generalize I.root (-(d * c⁻¹)) 2 = q at *
  obtain ⟨hc1, hc0⟩ := R.pos _ hc
  have hc2 := R.root_ne_zero hc1 hc0
  obtain ⟨ha1, ha0⟩ := R.pos _ ha
  have ha2 := R.root_ne_zero ha1 ha0
  have hr : ∀ v, c + d * v ^ 2 = c * (1 - (q * v) ^ 2) := fun v => by
    rw [mul_pow, hq2]; field_simp; ring
  have hs : ∀ v, a + b * v ^ 2 = a * (1 - (b * c * (d⁻¹ * a⁻¹)) * (q * v) ^ 2) := fun v => by
    rw [mul_pow, hq2]; field_simp; ring
  obtain ⟨h2, h1, h0⟩ := hF
  have n1 : ∀ᶠ v in 𝓝 t, I.root (c + d * v ^ 2) 2 ≠ 0 := h0.mono fun v hv => K.ne_zero_of_ne_zero_or_powDefined_neg_one hv
  obtain ⟨g1, g2, g3⟩ := C.hasDerivAt_ellipticE_of_scaled_arcsin R (t := t) (r := fun v => c + d * v ^ 2) (s := fun v => a + b * v ^ 2)
    hc ha hr hs h1 n1 h2
  refine ⟨⟨⟨ha1, ⟨hc1, Or.inl hc0, hk1⟩, Or.inl ⟨hc2, hq0⟩⟩,
    ⟨⟨⟨Or.inl hc0, hk1⟩, g1⟩, Or.inl ⟨ha0, hd0⟩⟩, g2⟩,
    (g3.const_mul (I.root a 2 * (q⁻¹ * (I.root c 2)⁻¹))).congr_deriv ?_⟩
  have := n1.self_of_nhds
  generalize I.root a 2 = A at *
  field_simp

theorem rubi01_01_02_03Rule051SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule051SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.heads rubi01_01_02_03Rule051SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm .real :=
  ⟨ellipticE_allHeadsHaveMeaning_real, fun E hE => rubi01_01_02_03Rule051SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (EllipticRadicandLaws.real E) (EllipticIntegralDerivativeLaws.real E)
    (EllipticEHeadHasItsMeaning.real hE)⟩

theorem rubi01_01_02_03Rule051SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_02_03Rule051SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.heads rubi01_01_02_03Rule051SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm .complex :=
  ⟨ellipticE_allHeadsHaveMeaning_complex, fun E hE => rubi01_01_02_03Rule051SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (EllipticRadicandLaws.complex E) (EllipticIntegralDerivativeLaws.complex E)
    (EllipticEHeadHasItsMeaning.complex hE)⟩

theorem rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (R : EllipticRadicandLaws I P) (C : EllipticIntegralDerivativeLaws I F E DF DE)
    (rdE : EllipticEHeadHasItsMeaning I E DE)
    {cs : List Condition} (hsub : ∀ env, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → ∀ c ∈ rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.conditions, ConditionHoldsWithPowers I P env c)
    (hm : ∀ env, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → EllipticEDefinedWhereIntegrandDefined I DE (env "b" * env "c" * (env "b" * env "c" + -(env "a" * env "d"))⁻¹)) :
    AntiderivativeHoldsForAllExponents I P "x" cs rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.body rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.result := by
  intro env hcs t hF
  replace hm := hm env hcs
  replace hcs := hsub env hcs
  simp [rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, rdE.val, rdE.dom,
    K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨⟨-, hdc⟩, hc, ⟨-, ha⟩⟩ := hcs
  have hk := R.neg_pos _ hdc
  obtain ⟨hk1, hk0⟩ := R.pos _ hk
  have hq0 := R.root_ne_zero hk1 hk0
  have hq2 := R.sq _ hk1
  have hd0 : d ≠ 0 := fun h => hk0 (by simp [h])
  generalize I.root (-(d * c⁻¹)) 2 = q at *
  obtain ⟨hc1, hc0⟩ := R.pos _ hc
  have hc2 := R.root_ne_zero hc1 hc0
  obtain ⟨ha1, ha0⟩ := R.pos _ ha
  have ha2 := R.root_ne_zero ha1 ha0
  have hr : ∀ v, c + d * v ^ 2 = c * (1 - (q * v) ^ 2) := fun v => by
    rw [mul_pow, hq2]; field_simp; ring
  have hm0 : b * c + -(a * d) ≠ 0 := fun h => ha0 (by
    field_simp
    linear_combination -h)
  have hs : ∀ v, a + b * v ^ 2 = (a + -(b * c * d⁻¹)) * (1 - (b * c * (b * c + -(a * d))⁻¹) * (1 - (q * v) ^ 2)) := fun v => by
    rw [mul_pow, hq2]; field_simp; ring
  obtain ⟨h2, h1, h0⟩ := hF
  have n1 : ∀ᶠ v in 𝓝 t, I.root (c + d * v ^ 2) 2 ≠ 0 := h0.mono fun v hv => K.ne_zero_of_ne_zero_or_powDefined_neg_one hv
  obtain ⟨g1, g2, g3⟩ := C.hasDerivAt_ellipticE_arccos R (t := t) (r := fun v => c + d * v ^ 2) (s := fun v => a + b * v ^ 2)
    hc ha hq0 hm hr hs h1 n1 h2
  refine ⟨⟨⟨⟨Or.inl hd0, ha1⟩, ⟨hc1, Or.inl hc0, hk1⟩, Or.inl ⟨hc2, hq0⟩⟩,
    ⟨⟨⟨Or.inl hc0, hk1⟩, g1⟩, Or.inl hm0⟩, g2⟩,
    (g3.const_mul (I.root (a + -(b * c * d⁻¹)) 2 * (q⁻¹ * (I.root c 2)⁻¹))).fun_neg.congr_deriv ?_⟩
  have := n1.self_of_nhds
  generalize I.root (a + -(b * c * d⁻¹)) 2 = A at *
  field_simp

theorem rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.heads rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm .complex :=
  ⟨ellipticE_allHeadsHaveMeaning_complex, fun E hE => rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (EllipticRadicandLaws.complex E) (EllipticIntegralDerivativeLaws.complex E)
    (EllipticEHeadHasItsMeaning.complex hE)
    (fun _ h => h) (fun _ _ => ellipticEDefinedWhereIntegrandDefined_complex _)⟩

theorem rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.heads rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm .complex := .of_off_all_cuts (by decide) rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm_holds_off_all_cuts

end

end OSR.Rubi
