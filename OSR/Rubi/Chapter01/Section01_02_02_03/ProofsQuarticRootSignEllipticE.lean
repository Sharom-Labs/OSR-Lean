module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules034To106
public import OSR.Toolkit.SlitRoots
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.FractionalPower.WithExt

@[expose] public section
noncomputable section

/-! # The quartic elliptic E chart with opposite-sign root scales -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology
/-- The opposite-sign root scales also permit a vanishing middle coefficient. -/
def rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAtOppositeRootSigns : CalculusRule := { rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerate with
  id := "integration.rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAtOppositeRootSigns"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:83"
  conditions := [.gt (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.int 0) (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.pow (.var "a") (.int (-1)))),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))))) (.int 0),
    .gt (.var "a") (.int 0),
    .gt (.int 0) (.var "c")] }

noncomputable def rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAtOppositeRootSigns.heads : List HeadSemantics := rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerate.heads

section slit

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F E : 𝕜 → 𝕜 → 𝕜} {DF DE : 𝕜 → 𝕜 → Prop}

theorem rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAtOppositeRootSigns_holds_of_laws [CompleteSpace 𝕜] [CharZero 𝕜] (K : PowerDerivativeLaws I P)
    (R : EllipticRadicandLaws I P)
    (C : EllipticIntegralDerivativeLaws I F E DF DE) (S : PositivityLaws I) (T : BranchCutPointLaws I) (rd : EllipticEHeadHasItsMeaning I E DE) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAtOppositeRootSigns.conditions rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAtOppositeRootSigns.body
      rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAtOppositeRootSigns.result := by
  intro env hcs t hF
  have pow4 : ∀ x, P.pow x 4 = x ^ 4 := fun x => by
    have := K.pow_int x 4
    push_cast at this
    exact this.trans (by norm_cast)
  simp [rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAtOppositeRootSigns, rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, rd.val, rd.dom,
      K.pow_neg_one, K.pow_two, pow4]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨hd, ⟨-, hs⟩, ⟨-, hed⟩, ha, hc⟩ := hcs
  have a0 := (R.pos _ ha).2
  have c0 := neg_ne_zero.mp (R.pos _ (R.neg_pos _ hc)).2
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨n, p, hn, hp, e1, e2, e3, e4, eA⟩ := T.exists_quartic_factorization R S hd hs ha hc
  have hD := (R.pos _ hd).1
  have n0 := (R.pos _ hn).2
  have p0 := (R.pos _ hp).2
  have h : ∀ᶠ v in 𝓝 t, SquareRootDefinedAndNonzero I (1 - n * v ^ 2) ∧ SquareRootDefinedAndNonzero I (1 + p * v ^ 2) ∧
      I.root (a + b * v ^ 2 + c * v ^ 4) 2 =
        I.root a 2 * (I.root (1 - n * v ^ 2) 2 * I.root (1 + p * v ^ 2) 2) := by
    filter_upwards [h1, h2] with v g1 g2
    obtain ⟨g3, g4⟩ := SquareRootDefinedAndNonzero.of_pos_mul R ha (eA v)
      (.of_root_ne_zero R g1 (K.ne_zero_of_ne_zero_or_powDefined_neg_one (by simpa using g2)))
    obtain ⟨g5, g6, g7⟩ := T.mul n p _ hn hp g3
    exact ⟨g5, g6, by rw [g4, g7]⟩
  generalize I.root (b ^ 2 + -(4 * a * c)) 2 = r at *
  have e5 : 2 * a * n * (a⁻¹ * 2⁻¹) = n := by field_simp
  have e6 : ∀ v, 1 + -(2 * a * n) * v ^ 2 * (a⁻¹ * 2⁻¹) = 1 - n * v ^ 2 := fun v => by
    field_simp; ring
  have e7 : ∀ v, 1 + 2 * a * p * v ^ 2 * (a⁻¹ * 2⁻¹) = 1 + p * v ^ 2 := fun v => by field_simp
  have e8 : 2 * a * n ≠ 0 := by simp [a0, n0]
  simp only [e1, e2, e3, e5, e6, e7]
  have hq := R.sq _ (R.pos _ hn).1
  have k1 := (SquareRootDefinedAndNonzero.of_pos R hn).ne R
  have k2 := (SquareRootDefinedAndNonzero.of_pos R ha).ne R
  have w1 : ∀ v, 1 - (I.root n 2 * v) ^ 2 = 1 - n * v ^ 2 := fun v => by rw [mul_pow, hq]
  have w2 : ∀ v, 1 - 2 * a * p * (-(2 * a * n))⁻¹ * (I.root n 2 * v) ^ 2 = 1 + p * v ^ 2 := fun v =>
      by
    rw [mul_pow, hq]; field_simp; ring
  obtain ⟨g1, g2, g3⟩ := C.hasDerivAt_ellipticE_of_arcsin (w := fun v => I.root n 2 * v) (t := t)
    (m := 2 * a * p * (-(2 * a * n))⁻¹) (h.mono fun v hv => by rw [w1]; exact hv.1)
    (h.mono fun v hv => by rw [w2]; exact hv.2.1)
    ((hasDerivAt_id' t).const_mul (I.root n 2))
  rw [w1, w2] at g3
  obtain ⟨o1, o2, o3⟩ := h.self_of_nhds
  have m1 := o1.ne R
  have m2 := o2.ne R
  have h1' := h.mono fun v hv => hv.1.1
  have h2' := h.mono fun v hv => hv.2.1.1
  have hn1 := (R.pos _ hn).1
  have h3 : ∀ᶠ v in 𝓝 t, I.root (a + b * v ^ 2 + c * v ^ 4) 2 ≠ 0 := h.mono fun v hv => by
    rw [hv.2.2]; exact mul_ne_zero k2 (mul_ne_zero (hv.1.ne R) (hv.2.1.ne R))
  have he : e = p * d := by
    have h2 := (R.pos 2 T.two_pos).2
    rw [e2, e4] at hed
    have : 2 * (a * n) * (e - p * d) = 0 := by linear_combination hed
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (mul_ne_zero h2 (mul_ne_zero a0 n0)))
  have ea := R.sq _ (R.pos _ ha).1
  have H := And.intro hD (Or.inl a0 : ¬a = 0 ∨ P.powDefined (2 * a) (-1))
  refine ⟨⟨⟨⟨⟨⟨H, hn1⟩, H, h1'⟩, H, h2'⟩, h1, h3.mono fun v hv => .inl ⟨c0, hv⟩⟩,
    ⟨⟨⟨H, hn1⟩, g1⟩, hD, .inl (neg_ne_zero.2 e8)⟩, g2⟩,
    ((g3.const_mul (d * (I.root a 2)⁻¹ * (I.root n 2)⁻¹)).congr_of_eventuallyEq
      (h.mono fun v hv => ?_)).congr_deriv ?_⟩
  · have := hv.1.ne R
    have := hv.2.1.ne R
    dsimp only
    rw [hv.2.2, he, e4]
    generalize I.root (1 - n * v ^ 2) 2 = X at *
    generalize I.root (1 + p * v ^ 2) 2 = Y at *
    generalize I.root n 2 = N at *
    rw [← hq]
    field_simp
  · rw [o3, he, show d + p * d * t ^ 2 = d * (1 + p * t ^ 2) by ring]
    nth_rw 2 [← R.sq _ o2.1]
    field_simp


theorem rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAtOppositeRootSigns_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAtOppositeRootSigns.heads
    rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAtOppositeRootSigns .complex :=
  ⟨ellipticE_allHeadsHaveMeaning_complex, fun E hE => rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAtOppositeRootSigns_holds_of_laws
    (PowerDerivativeLaws.complexWithHeads E)
    (EllipticRadicandLaws.complex E) (EllipticIntegralDerivativeLaws.complex E) (PositivityLaws.complex E) (BranchCutPointLaws.complex E)
    (EllipticEHeadHasItsMeaning.complex hE)⟩


theorem rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAtOppositeRootSigns_holds_complex :
    rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAtOppositeRootSigns.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAtOppositeRootSigns.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated []
    []
    rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAtOppositeRootSigns_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

end slit

end OSR.Rubi
