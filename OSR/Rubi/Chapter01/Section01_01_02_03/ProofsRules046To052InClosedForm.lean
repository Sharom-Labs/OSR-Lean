module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_03.StatedRules046To052
public import OSR.Toolkit.Elliptic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter01.Section01_01_02_03.ProofsRules045To052OfSqrtQuadraticBinomialInClosedForm

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.3: proofs (core v2 layout, docs/core-v2.md)

`∫ (a + b x²)^(±1/2) (c + d x²)^(-1/2) dx` for `c > 0` and `d/c < 0`.  With `y = √(-d/c) x`,
`c + d x² = c (1 - y²)`.  The results with `arcsin y` use `a + b x² = a (1 - m y²)`,
`m = b c/(a d)`, for `a > 0`; those with `arccos y` use `a + b x² = (a - b c/d) (1 - m (1 - y²))`,
`m = b c/(b c - a d)`, for `a - b c/d > 0`.

The results with `arccos` hold over ℝ only for `m ≤ 1` (`m < 1` for `EllipticF`), which is
`a ≥ 0` (`a > 0`): amplitudes beyond `π/2` occur, and there the result is not real for `m > 1`.
Over ℂ `EllipticF` needs `m ≠ 1`, which is `a ≠ 0`.  The rules with `arcsin`,
and #47 (`arccos` with `EllipticE`) over ℂ, are in `Proofs5`. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F E : 𝕜 → 𝕜 → 𝕜} {DF DE : 𝕜 → 𝕜 → Prop}

theorem rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (R : EllipticRadicandLaws I P) (C : EllipticIntegralDerivativeLaws I F E DF DE)
    (rdF : EllipticFHeadHasItsMeaning I F DF)
    {cs : List Condition} (hsub : ∀ env, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → ∀ c ∈ rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedForm.conditions.take 3, ConditionHoldsWithPowers I P env c)
    (hm : ∀ env, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → EllipticFDefinedWhereIntegrandDefined I DF (env "b" * env "c" * (env "b" * env "c" + -(env "a" * env "d"))⁻¹)) :
    AntiderivativeHoldsForAllExponents I P "x" cs rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedForm.body rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedForm.result := by
  intro env hcs t hF
  replace hm := hm env hcs
  replace hcs := hsub env hcs
  simp [rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedForm, List.take, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, rdF.val, rdF.dom,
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
  obtain ⟨⟨h2, h1⟩, h0⟩ := hF
  have n1 : ∀ᶠ v in 𝓝 t, I.root (c + d * v ^ 2) 2 ≠ 0 :=
    h0.mono fun v hv => right_ne_zero_of_mul (K.ne_zero_of_ne_zero_or_powDefined_neg_one (by simpa using hv))
  have n2 : ∀ᶠ v in 𝓝 t, I.root (a + b * v ^ 2) 2 ≠ 0 :=
    h0.mono fun v hv => left_ne_zero_of_mul (K.ne_zero_of_ne_zero_or_powDefined_neg_one (by simpa using hv))
  obtain ⟨g1, g2, g3⟩ := C.hasDerivAt_ellipticF_arccos R (t := t) (r := fun v => c + d * v ^ 2) (s := fun v => a + b * v ^ 2)
    hc ha hm hr hs h1 n1 h2 n2
  refine ⟨⟨⟨⟨⟨hc1, Or.inl hc0, hk1⟩, Or.inl hd0, ha1⟩, Or.inl ⟨⟨hc2, hq0⟩, ha2⟩⟩,
    ⟨⟨⟨Or.inl hc0, hk1⟩, g1⟩, Or.inl hm0⟩, g2⟩,
    (g3.const_mul ((I.root (a + -(b * c * d⁻¹)) 2)⁻¹ * (q⁻¹ * (I.root c 2)⁻¹))).fun_neg.congr_deriv ?_⟩
  have := n2.self_of_nhds
  have := n1.self_of_nhds
  generalize I.root (a + -(b * c * d⁻¹)) 2 = A at *
  field_simp

theorem rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedForm.heads rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨ellipticF_allHeadsHaveMeaning_complex, fun E hE => rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (EllipticRadicandLaws.complex E) (EllipticIntegralDerivativeLaws.complex E)
    (EllipticFHeadHasItsMeaning.complex hE)
    (fun _ h c hc => h c (List.mem_of_mem_take hc)) (fun env h => by
      have hp := (EllipticRadicandLaws.complex E).pos
      simp [rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedForm, ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, (PowerDerivativeLaws.complexWithHeads E).pow_neg_one] at h
      generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
      obtain ⟨⟨-, hdc⟩, -, ⟨-, hA⟩, ha⟩ := h
      have hd0 : d ≠ 0 := fun h =>
        (hp _ ((EllipticRadicandLaws.complex E).neg_pos _ hdc)).2 (by simp [h])
      have hA0 := (hp _ hA).2
      have hm0 : b * c + -(a * d) ≠ 0 := fun h => hA0 (by
        field_simp
        linear_combination -h)
      refine ellipticFDefinedWhereIntegrandDefined_complex fun h1 => mul_ne_zero ha hd0 ?_
      rw [mul_inv_eq_one₀ hm0] at h1
      linear_combination h1)⟩

theorem rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormNondegenerate.heads rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormNondegenerate .real :=
  ⟨ellipticF_allHeadsHaveMeaning_real, fun E hE => rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (EllipticRadicandLaws.real E) (EllipticIntegralDerivativeLaws.real E)
    (EllipticFHeadHasItsMeaning.real hE)
    (cs := rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormNondegenerate.conditions) (fun _ h c hc => h c ((by simp [rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormNondegenerate, rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedForm, List.take] :
      ∀ c ∈ rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedForm.conditions.take 3, c ∈ rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormNondegenerate.conditions) c hc))
    (fun env h => by
      simp [rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, (PowerDerivativeLaws.realWithHeads E).pow_neg_one, FieldInterpretation.withHeadInterpretation,
        FieldInterpretation.real] at h
      generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
      obtain ⟨⟨-, hdc⟩, hc, ⟨-, hA⟩, ha⟩ := h
      have hd : d < 0 := by
        have := mul_neg_of_neg_of_pos hdc hc
        rwa [inv_mul_cancel_right₀ hc.ne'] at this
      have h1 : 0 < b * c + -(a * d) := by
        have := mul_neg_of_pos_of_neg (sub_pos.2 hA) hd
        have h2 : (a - b * c * d⁻¹) * d = a * d - b * c := by have := hd.ne; field_simp
        linarith
      have := ha
      refine ellipticFDefinedWhereIntegrandDefined_real ?_
      rw [← div_eq_mul_inv, div_lt_one h1]
      linarith [mul_neg_of_pos_of_neg ha hd])⟩

theorem rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormNondegenerate.heads rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨ellipticF_allHeadsHaveMeaning_complex, fun E hE => rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (EllipticRadicandLaws.complex E) (EllipticIntegralDerivativeLaws.complex E)
    (EllipticFHeadHasItsMeaning.complex hE)
    (cs := rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormNondegenerate.conditions) (fun _ h c hc => h c ((by simp [rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormNondegenerate, rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedForm, List.take] :
      ∀ c ∈ rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedForm.conditions.take 3, c ∈ rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormNondegenerate.conditions) c hc))
    (fun env h => by
      have hp := (EllipticRadicandLaws.complex E).pos
      simp [rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, (PowerDerivativeLaws.complexWithHeads E).pow_neg_one] at h
      generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
      obtain ⟨⟨-, hdc⟩, -, ⟨-, hA⟩, hap⟩ := h
      have ha := (hp _ hap).2
      have hd0 : d ≠ 0 := fun h =>
        (hp _ ((EllipticRadicandLaws.complex E).neg_pos _ hdc)).2 (by simp [h])
      have hA0 := (hp _ hA).2
      have hm0 : b * c + -(a * d) ≠ 0 := fun h => hA0 (by
        field_simp
        linear_combination -h)
      refine ellipticFDefinedWhereIntegrandDefined_complex fun h1 => mul_ne_zero ha hd0 ?_
      rw [mul_inv_eq_one₀ hm0] at h1
      linear_combination h1)⟩

theorem rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate.heads rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate .real :=
  ⟨ellipticE_allHeadsHaveMeaning_real, fun E hE => rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (EllipticRadicandLaws.real E) (EllipticIntegralDerivativeLaws.real E)
    (EllipticEHeadHasItsMeaning.real hE)
    (cs := rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate.conditions) (fun _ h c hc => h c ((by simp [rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate, rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm] :
      ∀ c ∈ rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.conditions, c ∈ rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate.conditions) c hc))
    (fun env h => by
      simp [rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, (PowerDerivativeLaws.realWithHeads E).pow_neg_one, FieldInterpretation.withHeadInterpretation,
        FieldInterpretation.real] at h
      generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
      obtain ⟨⟨-, hdc⟩, hc, ⟨-, hA⟩, ha⟩ := h
      have hd : d < 0 := by
        have := mul_neg_of_neg_of_pos hdc hc
        rwa [inv_mul_cancel_right₀ hc.ne'] at this
      have h1 : 0 < b * c + -(a * d) := by
        have := mul_neg_of_pos_of_neg (sub_pos.2 hA) hd
        have h2 : (a - b * c * d⁻¹) * d = a * d - b * c := by have := hd.ne; field_simp
        linarith
      replace ha : 0 ≤ a := ha.elim le_of_lt fun h => h.ge
      refine ellipticEDefinedWhereIntegrandDefined_real ?_
      rw [← div_eq_mul_inv, div_le_one h1]
      linarith [mul_nonpos_of_nonneg_of_nonpos ha hd.le])⟩

theorem rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate.heads rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm_holds_off_all_cuts.1, fun E hE env h => rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm_holds_off_all_cuts.2 E hE env fun c hc =>
    h c ((by simp [rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate, rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm] :
      ∀ c ∈ rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.conditions, c ∈ rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate.conditions) c hc)⟩

end

end OSR.Rubi
