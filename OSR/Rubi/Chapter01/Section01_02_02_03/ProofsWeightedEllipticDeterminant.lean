module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules034To106
public import OSR.Toolkit.SlitRoots
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.EllipticReal

@[expose] public section
noncomputable section

/-! # Elliptic quartic primitives at the written determinant domain -/

namespace OSR.Rubi
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology
/-- The complex F needs a nonunit Legendre parameter, not a sign test. -/
def rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAtNonunitLegendreParameter : CalculusRule := { rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormNondegenerate with
  id := "integration.rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAtNonunitLegendreParameter"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:45"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .gt (.var "a") (.int 0),
    .gt (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .gt (.int 0) (.var "e"),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "e"))) (.int 0)] }

noncomputable def rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAtNonunitLegendreParameter.heads : List HeadSemantics := rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormNondegenerate.heads


/-- The real E permits the limiting Legendre parameter 1. -/
def rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormAtLegendreParameterAtMostOne : CalculusRule := { rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormNondegenerate with
  id := "integration.rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormAtLegendreParameterAtMostOne"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:49"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .gt (.var "a") (.int 0),
    .gt (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0),
    .gt (.int 0) (.var "e"),
    .ge (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "e"))) (.int 0)] }

noncomputable def rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormAtLegendreParameterAtMostOne.heads : List HeadSemantics := rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormNondegenerate.heads


theorem rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormAtLegendreParameterAtMostOne_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormAtLegendreParameterAtMostOne.heads rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormAtLegendreParameterAtMostOne .real := by
  refine ⟨ellipticE_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have hvE : ∀ φ m, E.head ⟨"rubi1", "EllipticE"⟩ [φ, m] = Heads.realEllipticE φ m :=
    (EllipticEHeadHasItsMeaning.real hE).val
  have hdE : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticE"⟩ [φ, m] ↔ Heads.RealEllipticEDomain φ m :=
    (EllipticEHeadHasItsMeaning.real hE).dom
  simp [rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormAtLegendreParameterAtMostOne, rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hvE, hdE, K.pow_two,
    K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real,
    pow_four_real, pow_four_defined_iff_true] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨A, hA⟩ : ∃ f : ℝ → ℝ, ∀ v, a + b * v ^ 2 + c * v ^ 4 = f v := ⟨_, fun _ => rfl⟩
  have dA : HasDerivAt A (2 * b * t + 4 * c * t ^ 3) t := by
    rw [show A = fun v => a + b * v ^ 2 + c * v ^ 4 from funext fun v => (hA v).symm]
    exact (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add (((hasDerivAt_id' t).fun_pow 4).const_mul _)).congr_deriv (by simp; ring)
  simp only [hA] at hF ⊢
  obtain ⟨hab, ha, hd, b0, c0, -, he0, hbd⟩ := hcs
  obtain ⟨h1, h2⟩ := hF
  have h : ∀ᶠ v in 𝓝 t, 0 ≤ A v ∧ 0 < d + e * v ^ 2 := by
    filter_upwards [h1, h2.2] with v hv hD
    exact ⟨hv, pos_of_sqrt_ne (ne_zero_of_or_pow_neg_one_defined_real hD id)⟩
  obtain ⟨k, hk⟩ : ∃ k, e * d⁻¹ = -k := ⟨-(e * d⁻¹), (neg_neg _).symm⟩
  have hk0 : 0 < k := by
    have := mul_neg_of_neg_of_pos he0 (inv_pos.2 hd)
    linarith
  have he : e = -k * d := by rw [← hk]; field_simp
  subst he
  have hc : c = -(b * k) := by
    have : d * (c + b * k) = 0 := by linear_combination hab
    linarith [(mul_eq_zero.1 this).resolve_left hd.ne']
  have hm : b * d * ((-k * d)⁻¹ * (a⁻¹ * 4⁻¹)) ≤ 1 := by
    rw [show b * d * ((-k * d)⁻¹ * (a⁻¹ * 4⁻¹)) = -b / (4 * a * k) by field_simp,
      div_le_one (by positivity)]
    have hh : 0 ≤ d * (b + 4 * a * k) := by
      rcases hbd with hbd | hbd
      · exact le_of_lt (by nlinarith only [hbd])
      · exact Eq.le (by linear_combination -hbd)
    linarith [(mul_nonneg_iff_of_pos_left hd).1 hh]
  have hq2 := Real.sq_sqrt hk0.le
  have hq := Real.sqrt_pos.2 hk0
  have hD : ∀ v, d + -k * d * v ^ 2 = d * (1 - (√k * v) ^ 2) := fun v => by rw [mul_pow, hq2]; ring
  have p1 : ∀ v, 0 < d + -k * d * v ^ 2 → 0 < 1 - (√k * v) ^ 2 := fun v hv => by
    rw [hD] at hv; exact pos_of_mul_pos_right hv hd.le
  simp only [hk, neg_neg] at *
  have hle := h.mono fun v hv => neg_one_le_and_le_one_of_sq_eq (y := √k * v) rfl (p1 v hv.2).le
  have hl1 := hle.mono fun v hv => hv.1
  have hl2 := hle.mono fun v hv => hv.2
  obtain ⟨pA, pD⟩ := h.self_of_nhds
  have dq : HasDerivAt (fun v => √k * v) √k t := by simpa using (hasDerivAt_id t).const_mul √k
  have das := (hasDerivAt_arcsin_of_sq (w := fun v => √k * v) dq rfl (p1 t pD)).const_mul 2
  have hS : 1 - b * d * ((-k * d)⁻¹ * (a⁻¹ * 4⁻¹)) * Real.sin (2 * Real.arcsin (√k * t)) ^ 2 =
      A t / a := by
    rw [Real.sin_two_mul, mul_pow, mul_pow, Real.sin_arcsin hl1.self_of_nhds hl2.self_of_nhds,
      Real.cos_arcsin, Real.sq_sqrt (p1 t pD).le, mul_pow, hq2, ← hA, hc]
    field_simp
    ring
  have hdE : ∀ᶠ v in 𝓝 t, Heads.RealEllipticEDomain (2 * Real.arcsin (√k * v))
      (b * d * ((-k * d)⁻¹ * (a⁻¹ * 4⁻¹))) := .of_forall fun _ => Or.inl hm
  refine ⟨by ell_dom h, ?_⟩
  refine ((hasDerivAt_realEllipticE_comp (g := fun v => 2 * Real.arcsin (√k * v)) das hS).const_mul _).congr_deriv ?_
  rw [hD, Real.sqrt_mul hd.le, Real.sqrt_div pA]
  have := Real.sqrt_pos.2 (p1 t pD)
  have q1 := Real.sq_sqrt ha.le
  have := Real.sqrt_pos.2 ha
  field_simp


end

section slit

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F E : 𝕜 → 𝕜 → 𝕜} {DF DE : 𝕜 → 𝕜 → Prop}

theorem rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAtNonunitLegendreParameter_holds_of_laws [CompleteSpace 𝕜] [CharZero 𝕜] (K : PowerDerivativeLaws I P)
    (R : EllipticRadicandLaws I P)
    (C : EllipticIntegralDerivativeLaws I F E DF DE) (S : PositivityLaws I) (T : BranchCutPointLaws I) (rd : EllipticFHeadHasItsMeaning I F DF)
    (hf : ∀ m, m ≠ 1 → EllipticFDefinedWhereIntegrandDefined I DF m) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAtNonunitLegendreParameter.conditions rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAtNonunitLegendreParameter.body
      rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAtNonunitLegendreParameter.result := by
  intro env hcs t hF
  have pow4 : ∀ x, P.pow x 4 = x ^ 4 := fun x => by
    have := K.pow_int x 4
    push_cast at this
    exact this.trans (by norm_cast)
  simp [rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAtNonunitLegendreParameter, rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, rd.val, rd.dom,
      K.pow_neg_one, K.pow_two, pow4]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨hab, ha, hd, e0, b0, c0, he, hbd⟩ := hcs
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have a0 := (R.pos _ ha).2
  have d0 := (R.pos _ hd).2
  have h2' := (R.pos 2 T.two_pos).2
  have hk : I.lt 0 (-(e * d⁻¹)) := by
    rw [← neg_mul]; exact S.mul _ _ (R.neg_pos _ he) (S.inv _ hd)
  generalize hk' : -(e * d⁻¹) = k at *
  have hek : e = -(k * d) := by rw [← hk']; field_simp
  subst hek
  have k0 := (R.pos _ hk).2
  have hc : c = -(b * k) := by
    have : d * (c + b * k) = 0 := by linear_combination hab
    linear_combination (mul_eq_zero.1 this).resolve_left d0
  have hm : b * d * ((-(k * d))⁻¹ * (a⁻¹ * 4⁻¹)) ≠ 1 := fun hm => hbd (by
    field_simp at hm; linear_combination -d * hm)
  have hq := R.sq _ (R.pos _ hk).1
  have eD : ∀ v, d + -(k * d) * v ^ 2 = d * (1 - (I.root k 2 * v) ^ 2) := fun v => by
    rw [mul_pow, hq]; ring
  have h : ∀ᶠ v in 𝓝 t, SquareRootDefinedAndNonzero I (a + b * v ^ 2 + c * v ^ 4) ∧ SquareRootDefinedAndNonzero I (d + -(k * d) * v ^ 2) := by
    filter_upwards [h1, h2, h3] with v g1 g2 g3
    have g3 : I.root (d + -(k * d) * v ^ 2) 2 * I.root (a + b * v ^ 2 + c * v ^ 4) 2 ≠ 0 :=
      K.ne_zero_of_ne_zero_or_powDefined_neg_one (by simpa using g3)
    exact ⟨.of_root_ne_zero R g2 (right_ne_zero_of_mul g3), .of_root_ne_zero R g1 (left_ne_zero_of_mul g3)⟩
  have eS : ∀ v, SquareRootDefinedAndNonzero I (d + -(k * d) * v ^ 2) →
      1 - b * d * ((-(k * d))⁻¹ * (a⁻¹ * 4⁻¹)) * I.sin (2 * I.fn .arcsin (I.root k 2 * v)) ^ 2 =
        a⁻¹ * (a + b * v ^ 2 + c * v ^ 4) := fun v hv => by
    obtain ⟨g1, -⟩ := C.arcsin _ (SquareRootDefinedAndNonzero.of_pos_mul R hd (eD v) hv).1.1 (SquareRootDefinedAndNonzero.of_pos_mul R hd
        (eD v) hv).1.2
    have hs := C.sin_arcsin _ g1
    have hc2 := C.sq (I.fn .arcsin (I.root k 2 * v))
    rw [hs, mul_pow, hq] at hc2
    have : I.cos (I.fn .arcsin (I.root k 2 * v)) ^ 2 = 1 - k * v ^ 2 := by linear_combination hc2
    rw [T.sin_two, hs, mul_pow, mul_pow, mul_pow, this, hq, hc]
    field_simp; ring
  have h5 := h.mono fun v hv => SquareRootDefinedAndNonzero.mul R S (S.inv _ ha) hv.1
  have h6 := h.mono fun v hv => (SquareRootDefinedAndNonzero.of_pos_mul R hd (eD v) hv.2)
  have h7 := h.mono fun v hv => C.arcsin _ (SquareRootDefinedAndNonzero.of_pos_mul R hd (eD v) hv.2).1.1
    (SquareRootDefinedAndNonzero.of_pos_mul R hd (eD v) hv.2).1.2
  have hdm : ∀ᶠ v in 𝓝 t, DF (2 * I.fn .arcsin (I.root k 2 * v))
      (b * d * ((-(k * d))⁻¹ * (a⁻¹ * 4⁻¹))) := (h.and h5).mono fun v hv =>
    hf _ hm _ (by rw [eS v hv.1.2]; exact hv.2.1.1) (by rw [eS v hv.1.2]; exact hv.2.1.2)
  obtain ⟨oA, oD⟩ := h.self_of_nhds
  have dq := ((h7.self_of_nhds.2.comp t ((hasDerivAt_id' t).const_mul (I.root k 2))).const_mul 2)
  have ia := (T.inv _ (SquareRootDefinedAndNonzero.of_pos R ha)).2
  have ka := (SquareRootDefinedAndNonzero.of_pos R ha).ne R
  have kd := (SquareRootDefinedAndNonzero.of_pos R hd).ne R
  have kk := (SquareRootDefinedAndNonzero.of_pos R hk).ne R
  have nA := oA.ne R
  have n6 := h6.self_of_nhds.1.ne R
  have dF := (C.derivF _ _ hdm.self_of_nhds).comp t dq
  rw [eS t oD] at dF
  refine ⟨⟨⟨⟨⟨(R.pos _ ha).1, (R.pos _ hd).1⟩, .inl d0, (R.pos _ hk).1⟩, .inl ⟨⟨ka, kd⟩, kk⟩⟩,
    ⟨⟨⟨.inl d0, (R.pos _ hk).1⟩, h7.mono fun v hv => hv.1⟩, .inl ⟨a0, e0⟩⟩, hdm⟩,
    (dF.const_mul _).congr_deriv ?_⟩
  rw [h5.self_of_nhds.2, ia, h6.self_of_nhds.2]
  field_simp


theorem rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAtNonunitLegendreParameter_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAtNonunitLegendreParameter.heads
    rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAtNonunitLegendreParameter .complex := .of_off_all_cuts (by decide) <|
  ⟨ellipticF_allHeadsHaveMeaning_complex, fun E hE => rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAtNonunitLegendreParameter_holds_of_laws
    (PowerDerivativeLaws.complexWithHeads E)
    (EllipticRadicandLaws.complex E) (EllipticIntegralDerivativeLaws.complex E) (PositivityLaws.complex E) (BranchCutPointLaws.complex E)
    (EllipticFHeadHasItsMeaning.complex hE) fun _ h => ellipticFDefinedWhereIntegrandDefined_complex h⟩


end slit

end OSR.Rubi
