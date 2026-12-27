module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules023To092
public import OSR.Toolkit.SqrtRatio
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.ErrorIntegrals
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.PolyLogArcs
import OSR.Toolkit.PowerSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: proofs (core v2 layout, docs/core-v2.md)

Products with `(d + e x²)^(-1/2)` whose integrals have `√(1 + u) / √(1 - u)` with `u = -c x`. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {Lis : 𝕜 → 𝕜 → 𝕜} {DLis : Set 𝕜} {i : 𝕜}

/-- RUBI 7.3.1 #37, in any interpretation with these laws. -/
theorem rubi07_03_04Rule023LinearInArctanhOverSqrtQuadraticBinomialClosedForm_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I)
    (pl : PolyLogDerivativeLaws I Lis DLis) (R : SqrtRatioDerivativeLaws I Lis DLis i)
    (hi : I.ext.head ⟨"nums1", "i"⟩ [] = i ∧ I.ext.headDefined ⟨"nums1", "i"⟩ []) :
    AntiderivativeHoldsForAllExponents I P "x" rubi07_03_04Rule023LinearInArctanhOverSqrtQuadraticBinomialClosedForm.conditions rubi07_03_04Rule023LinearInArctanhOverSqrtQuadraticBinomialClosedForm.body rubi07_03_04Rule023LinearInArctanhOverSqrtQuadraticBinomialClosedForm.result := by
  intro env hcs t hF
  simp [rubi07_03_04Rule023LinearInArctanhOverSqrtQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, pl.head, pl.dom, K.pow_neg_one,
    K.pow_two, hi.1, hi.2] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨he, hd, -, hc, -⟩ := hcs
  obtain ⟨ha, hr, hq⟩ := hF
  obtain ⟨⟨r1, r2⟩, ho, e1⟩ := R.near (κ := -c) K hd (by
    linear_combination he) hr hq
  have key : ∀ v, I.root (1 + -(c * v)) 2 * (I.root (1 + c * v) 2)⁻¹ =
      sqrtRatio I (-c * v) := fun v => by simp [sqrtRatio]
  have h1 : ∀ᶠ v in 𝓝 t, I.rootDefined (1 + -(c * v)) 2 :=
    ho.mono fun _ h => by simpa using h.1.1
  have h2 : ∀ᶠ v in 𝓝 t, I.rootDefined (1 + c * v) 2 := ho.mono fun _ h => by simpa using h.2.1
  have h3 : ∀ᶠ v in 𝓝 t, ¬I.root (1 + c * v) 2 = 0 ∨ P.powDefined (I.root (1 + c * v) 2) (-1) :=
    ho.mono fun _ h => .inl (by simpa using h.2.2)
  have key' : ∀ v, i * I.root (1 + -(c * v)) 2 * (I.root (1 + c * v) 2)⁻¹ =
      i * sqrtRatio I (-c * v) := fun v => by rw [mul_assoc, key]
  simp only [key, key'] at *
  have h4 := ho.mono fun _ h => (R.arctan _ h).1
  have h5 := ho.mono fun _ h => (R.arctan _ h).2.2.1
  have h6 := ho.mono fun _ h => (R.arctan _ h).2.2.2.1
  have hk : ¬c = 0 ∧ ¬I.root d 2 = 0 ∨ P.powDefined (c * I.root d 2) (-1) := .inl ⟨hc, r2⟩
  obtain ⟨H1, H2⟩ := R.hasDerivAt_arctan_and_polylog_sqrtRatio pl ic two_ne_zero ho.self_of_nhds
  have H3 := (hasDerivAt_arctanh_const_mul ic ha.self_of_nhds).2.congr_deriv (g' := c * (1 - (-c * t) ^ 2)⁻¹) (by
    rw [show c ^ 2 * t ^ 2 - 1 ^ 2 = -(1 - (-c * t) ^ 2) by ring, inv_neg]; ring)
  refine ⟨by repeat' apply And.intro
             all_goals first | assumption, ?_⟩
  refine (((((H3.const_mul b).const_add a).fun_mul H1).const_mul
    (-(2 * ((I.root d 2)⁻¹ * c⁻¹)))).fun_add
    (H2.const_mul (-(i * b * ((I.root d 2)⁻¹ * c⁻¹))))).congr_deriv ?_ |>.congr_of_eventuallyEq
      (.of_forall fun v => ?_)
  swap
  · ring
  rw [e1, mul_inv (I.root d 2)]
  generalize (1 - (-c * t) ^ 2)⁻¹ = W
  generalize (I.root (1 + -c * t) 2 * I.root (1 + -(-c * t)) 2)⁻¹ = V
  have hcc : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
  linear_combination ((a + b * I.fn .arctanh (c * t)) * (I.root d 2)⁻¹ * V -
    2 * (I.root d 2)⁻¹ * b * W * I.arctan (sqrtRatio I (-c * t)) * (1 + i ^ 2)) * hcc -
    2 * (I.root d 2)⁻¹ * b * W * I.arctan (sqrtRatio I (-c * t)) * R.i_sq

/-- RUBI 7.3.1 #37, over ℂ. -/
theorem rubi07_03_04Rule023LinearInArctanhOverSqrtQuadraticBinomialClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule023LinearInArctanhOverSqrtQuadraticBinomialClosedForm.heads rubi07_03_04Rule023LinearInArctanhOverSqrtQuadraticBinomialClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule023LinearInArctanhOverSqrtQuadraticBinomialClosedForm.heads, Heads.polyLog, Heads.imaginaryUnit],
    fun E hE => by
      have pl := PolyLogDerivativeLaws.complex (hE.of_single_head (by simp [rubi07_03_04Rule023LinearInArctanhOverSqrtQuadraticBinomialClosedForm.heads]))
      exact rubi07_03_04Rule023LinearInArctanhOverSqrtQuadraticBinomialClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (inverseFunctionDerivativeLaws_complexWithHeads E) pl
        (.complex E pl rfl)
        (imaginaryUnit_complex (by simp [rubi07_03_04Rule023LinearInArctanhOverSqrtQuadraticBinomialClosedForm.heads]) hE)⟩

/-- RUBI 7.3.1 #38, in any interpretation with these laws. -/
theorem rubi07_03_04Rule024LinearInArccothOverSqrtQuadraticBinomialClosedForm_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I)
    (pl : PolyLogDerivativeLaws I Lis DLis) (R : SqrtRatioDerivativeLaws I Lis DLis i)
    (hi : I.ext.head ⟨"nums1", "i"⟩ [] = i ∧ I.ext.headDefined ⟨"nums1", "i"⟩ []) :
    AntiderivativeHoldsForAllExponents I P "x" rubi07_03_04Rule024LinearInArccothOverSqrtQuadraticBinomialClosedForm.conditions rubi07_03_04Rule024LinearInArccothOverSqrtQuadraticBinomialClosedForm.body rubi07_03_04Rule024LinearInArccothOverSqrtQuadraticBinomialClosedForm.result := by
  intro env hcs t hF
  simp [rubi07_03_04Rule024LinearInArccothOverSqrtQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, pl.head, pl.dom, K.pow_neg_one,
    K.pow_two, hi.1, hi.2] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨he, hd, -, hc, -⟩ := hcs
  obtain ⟨⟨hx, ha⟩, hr, hq⟩ := hF
  have hx0 : ∀ᶠ v in 𝓝 t, v ≠ 0 := hx.mono fun v h =>
    h.elim And.right fun h => right_ne_zero_of_mul (K.ne_zero _ _ h)
  obtain ⟨⟨r1, r2⟩, ho, e1⟩ := R.near (κ := -c) K hd (by
    linear_combination he) hr hq
  have key : ∀ v, I.root (1 + -(c * v)) 2 * (I.root (1 + c * v) 2)⁻¹ =
      sqrtRatio I (-c * v) := fun v => by simp [sqrtRatio]
  have h1 : ∀ᶠ v in 𝓝 t, I.rootDefined (1 + -(c * v)) 2 :=
    ho.mono fun _ h => by simpa using h.1.1
  have h2 : ∀ᶠ v in 𝓝 t, I.rootDefined (1 + c * v) 2 := ho.mono fun _ h => by simpa using h.2.1
  have h3 : ∀ᶠ v in 𝓝 t, ¬I.root (1 + c * v) 2 = 0 ∨ P.powDefined (I.root (1 + c * v) 2) (-1) :=
    ho.mono fun _ h => .inl (by simpa using h.2.2)
  have key' : ∀ v, i * I.root (1 + -(c * v)) 2 * (I.root (1 + c * v) 2)⁻¹ =
      i * sqrtRatio I (-c * v) := fun v => by rw [mul_assoc, key]
  simp only [key, key'] at *
  have h4 := ho.mono fun _ h => (R.arctan _ h).1
  have h5 := ho.mono fun _ h => (R.arctan _ h).2.2.1
  have h6 := ho.mono fun _ h => (R.arctan _ h).2.2.2.1
  have hk : ¬c = 0 ∧ ¬I.root d 2 = 0 ∨ P.powDefined (c * I.root d 2) (-1) := .inl ⟨hc, r2⟩
  obtain ⟨H1, H2⟩ := R.hasDerivAt_arctan_and_polylog_sqrtRatio pl ic two_ne_zero ho.self_of_nhds
  have H3 := (hasDerivAt_arctanh_inv_const_mul ic hc hx0.self_of_nhds (by simpa using ha.self_of_nhds)).2.congr_deriv
    (g' := c * (1 - (-c * t) ^ 2)⁻¹) (by
      rw [show c ^ 2 * t ^ 2 - 1 ^ 2 = -(1 - (-c * t) ^ 2) by ring, inv_neg]; ring)
  simp only [mul_inv_rev] at H3
  refine ⟨by repeat' apply And.intro
             all_goals first | assumption, ?_⟩
  refine (((((H3.const_mul b).const_add a).fun_mul H1).const_mul
    (-(2 * ((I.root d 2)⁻¹ * c⁻¹)))).fun_add
    (H2.const_mul (-(i * b * ((I.root d 2)⁻¹ * c⁻¹))))).congr_deriv ?_ |>.congr_of_eventuallyEq
      (.of_forall fun v => ?_)
  swap
  · ring
  rw [e1, mul_inv (I.root d 2)]
  generalize (1 - (-c * t) ^ 2)⁻¹ = W
  generalize (I.root (1 + -c * t) 2 * I.root (1 + -(-c * t)) 2)⁻¹ = V
  have hcc : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
  linear_combination ((a + b * I.fn .arctanh (t⁻¹ * c⁻¹)) * (I.root d 2)⁻¹ * V -
    2 * (I.root d 2)⁻¹ * b * W * I.arctan (sqrtRatio I (-c * t)) * (1 + i ^ 2)) * hcc -
    2 * (I.root d 2)⁻¹ * b * W * I.arctan (sqrtRatio I (-c * t)) * R.i_sq

/-- RUBI 7.3.1 #38, over ℂ. -/
theorem rubi07_03_04Rule024LinearInArccothOverSqrtQuadraticBinomialClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule024LinearInArccothOverSqrtQuadraticBinomialClosedForm.heads rubi07_03_04Rule024LinearInArccothOverSqrtQuadraticBinomialClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule024LinearInArccothOverSqrtQuadraticBinomialClosedForm.heads, Heads.polyLog, Heads.imaginaryUnit],
    fun E hE => by
      have pl := PolyLogDerivativeLaws.complex (hE.of_single_head (by simp [rubi07_03_04Rule024LinearInArccothOverSqrtQuadraticBinomialClosedForm.heads]))
      exact rubi07_03_04Rule024LinearInArccothOverSqrtQuadraticBinomialClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (inverseFunctionDerivativeLaws_complexWithHeads E) pl
        (.complex E pl rfl)
        (imaginaryUnit_complex (by simp [rubi07_03_04Rule024LinearInArccothOverSqrtQuadraticBinomialClosedForm.heads]) hE)⟩

/-- RUBI 7.3.1 #104, in any interpretation with these laws. -/
theorem rubi07_03_04Rule092LinearInArccothOverProductOfXAndSqrtQuadraticBinomialClosedForm_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I)
    (pl : PolyLogDerivativeLaws I Lis DLis) (R : SqrtRatioDerivativeLaws I Lis DLis i) :
    AntiderivativeHoldsForAllExponents I P "x" rubi07_03_04Rule092LinearInArccothOverProductOfXAndSqrtQuadraticBinomialClosedForm.conditions rubi07_03_04Rule092LinearInArccothOverProductOfXAndSqrtQuadraticBinomialClosedForm.body rubi07_03_04Rule092LinearInArccothOverProductOfXAndSqrtQuadraticBinomialClosedForm.result := by
  intro env hcs t hF
  simp [rubi07_03_04Rule092LinearInArccothOverProductOfXAndSqrtQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, pl.head, pl.dom, K.pow_neg_one,
    K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨he, hd, -, hc, -⟩ := hcs
  obtain ⟨⟨hx, ha⟩, hr, hq⟩ := hF
  have hx0 : ∀ᶠ v in 𝓝 t, v ≠ 0 := hx.mono fun v h =>
    h.elim And.right fun h => right_ne_zero_of_mul (K.ne_zero _ _ h)
  have hq' : ∀ᶠ v in 𝓝 t, ¬I.root (d + e * v ^ 2) 2 = 0 ∨
      P.powDefined (I.root (d + e * v ^ 2) 2) (-1) :=
    hq.mono fun v h => .inl (h.elim And.right fun h => right_ne_zero_of_mul (K.ne_zero _ _ h))
  obtain ⟨⟨r1, r2⟩, ho, e1⟩ := R.near (κ := -c) K hd (by
    linear_combination he) hr hq'
  have key : ∀ v, I.root (1 + -(c * v)) 2 * (I.root (1 + c * v) 2)⁻¹ =
      sqrtRatio I (-c * v) := fun v => by simp [sqrtRatio]
  have h1 : ∀ᶠ v in 𝓝 t, I.rootDefined (1 + -(c * v)) 2 :=
    ho.mono fun _ h => by simpa using h.1.1
  have h2 : ∀ᶠ v in 𝓝 t, I.rootDefined (1 + c * v) 2 := ho.mono fun _ h => by simpa using h.2.1
  have h3 : ∀ᶠ v in 𝓝 t, ¬I.root (1 + c * v) 2 = 0 ∨ P.powDefined (I.root (1 + c * v) 2) (-1) :=
    ho.mono fun _ h => .inl (by simpa using h.2.2)
  simp only [key] at *
  have h7 : ∀ᶠ v in 𝓝 t, I.fnDefined .arctanh (sqrtRatio I (-c * v)) ∧
      -sqrtRatio I (-c * v) ∈ DLis ∧ sqrtRatio I (-c * v) ∈ DLis := by
    filter_upwards [ho, ha, hx0] with v g1 g2 g3
    have g := R.arctanh _ g1 (by simpa using g2) (mul_ne_zero (neg_ne_zero.2 hc) g3)
    exact ⟨g.1, g.2.1, g.2.2.1⟩
  have h4 := h7.mono fun _ h => h.1
  have h5 := h7.mono fun _ h => h.2.1
  have h6 := h7.mono fun _ h => h.2.2
  have hk : ¬I.root d 2 = 0 ∨ P.powDefined (I.root d 2) (-1) := .inl r2
  obtain ⟨H1, H2⟩ := R.hasDerivAt_arctanh_and_polylog_sqrtRatio pl ic two_ne_zero ho.self_of_nhds
    (by simpa using ha.self_of_nhds) (mul_ne_zero (neg_ne_zero.2 hc) hx0.self_of_nhds)
  have H3 := (hasDerivAt_arctanh_inv_const_mul ic hc hx0.self_of_nhds (by simpa using ha.self_of_nhds)).2.congr_deriv
    (g' := c * (1 - (-c * t) ^ 2)⁻¹) (by
      rw [show c ^ 2 * t ^ 2 - 1 ^ 2 = -(1 - (-c * t) ^ 2) by ring, inv_neg]; ring)
  simp only [mul_inv_rev] at H3
  refine ⟨by repeat' apply And.intro
             all_goals first | assumption, ?_⟩
  refine (((((H3.const_mul b).const_add a).fun_mul H1).const_mul (-(2 * (I.root d 2)⁻¹))).fun_add
    (H2.const_mul (b * (I.root d 2)⁻¹))).congr_deriv ?_ |>.congr_of_eventuallyEq
      (.of_forall fun v => ?_)
  swap
  · ring
  rw [e1, mul_inv (I.root d 2)]
  ring

/-- RUBI 7.3.1 #104, over ℂ. -/
theorem rubi07_03_04Rule092LinearInArccothOverProductOfXAndSqrtQuadraticBinomialClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule092LinearInArccothOverProductOfXAndSqrtQuadraticBinomialClosedForm.heads rubi07_03_04Rule092LinearInArccothOverProductOfXAndSqrtQuadraticBinomialClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule092LinearInArccothOverProductOfXAndSqrtQuadraticBinomialClosedForm.heads, Heads.polyLog],
    fun E hE => by
      have pl := PolyLogDerivativeLaws.complex (hE.of_single_head (by simp [rubi07_03_04Rule092LinearInArccothOverProductOfXAndSqrtQuadraticBinomialClosedForm.heads]))
      exact rubi07_03_04Rule092LinearInArccothOverProductOfXAndSqrtQuadraticBinomialClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (inverseFunctionDerivativeLaws_complexWithHeads E) pl
        (.complex E pl rfl)⟩

end

end OSR.Rubi
