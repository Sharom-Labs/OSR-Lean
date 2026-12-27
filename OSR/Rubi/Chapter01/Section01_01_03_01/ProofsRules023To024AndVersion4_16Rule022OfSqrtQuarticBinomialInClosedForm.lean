module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_01.StatedRules023To026AndVersion4_16Rule022
public import OSR.Toolkit.SlitRoots
import OSR.FractionalPower.WithExt
import OSR.Toolkit.EllipticReal
import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.1: proofs (core v2 layout, docs/core-v2.md)

Results in elliptic integrals, over ℝ: the derivative of the amplitude times the integrand of the
elliptic integral, with the algebraic factors of the result locally constant. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

/-- RUBI 1.1.3.1 #59, over ℝ. -/
theorem rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedForm.heads rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedForm .real := by
  refine ⟨ellipticF_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have hvF : ∀ φ m, E.head ⟨"rubi1", "EllipticF"⟩ [φ, m] = Heads.realEllipticF φ m :=
    (EllipticFHeadHasItsMeaning.real hE).val
  have hdF : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticF"⟩ [φ, m] ↔ Heads.RealEllipticDomain φ m :=
    (EllipticFHeadHasItsMeaning.real hE).dom
  simp [rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hvF, hdF, K.pow_two,
    K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real,
    pow_four_real, pow_four_defined_iff_true] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨A, hA⟩ : ∃ f : ℝ → ℝ, ∀ v, a + b * v ^ 4 = f v := ⟨_, fun _ => rfl⟩
  have dA : HasDerivAt A (4 * b * t ^ 3) t := by
    rw [show A = fun v => a + b * v ^ 4 from funext fun v => (hA v).symm]
    exact (((hasDerivAt_id' t).fun_pow 4).const_mul _).const_add _ |>.congr_deriv (by simp; ring)
  simp only [hA] at hF ⊢
  obtain ⟨⟨-, hba⟩, a0, b0⟩ := hcs
  obtain ⟨h1, h2⟩ := hF
  have h : ∀ᶠ v in 𝓝 t, 0 < A v := h2.mono fun v hv => pos_of_sqrt_ne (ne_zero_of_or_pow_neg_one_defined_real hv id)
  have pA := h.self_of_nhds
  have ha : 0 < a := by
    by_contra hn
    have ha : a < 0 := lt_of_le_of_ne (not_lt.1 hn) a0
    have hb : b < 0 := by
      have := mul_neg_of_pos_of_neg hba ha
      rwa [inv_mul_cancel_right₀ a0] at this
    have := hA t; nlinarith [sq_nonneg (t ^ 2)]
  obtain ⟨hqd, q, hq, hq4, hqe⟩ := exists_pow_one_fourth_eq_real (E := E) hba
  simp only [hqe] at *
  have e : ∀ v, A v = a * ((1 + (q * v) ^ 2) ^ 2 - 4 * 2⁻¹ * (q * v) ^ 2) := fun v => by
    rw [← hA, show b = a * q ^ 4 by rw [hq4]; field_simp]; ring
  have hs := h.mono fun v hv => (sqrt_quartic_mul_inv_one_add_sq_sq (q := q) ha hv).1
  have hdm : ∀ᶠ v in 𝓝 t, Heads.RealEllipticDomain (2 * Real.arctan (q * v)) 2⁻¹ :=
    .of_forall fun v => Heads.realEllipticDomain_of_lt_one (by norm_num) _
  refine ⟨by ell_dom h, ?_⟩
  refine (((hasDerivAt_ellipticF_two_mul_arctan ha pA (by norm_num) (e t)).const_mul (2 * q * √a)⁻¹).congr_of_eventuallyEq
    (h.mono fun v hv => ?_)).congr_deriv ?_
  · dsimp only
    rw [(sqrt_quartic_mul_inv_one_add_sq_sq ha hv).2]
    have := Real.sqrt_pos.2 hv
    field_simp
  · field_simp

/-- Rubi 4.17.3.0 1.1.3.1 #24, over ℝ. -/
theorem rubi01_01_03_01Rule024OneOverSqrtQuarticBinomialClosedForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule024OneOverSqrtQuarticBinomialClosedForm.heads rubi01_01_03_01Rule024OneOverSqrtQuarticBinomialClosedForm .real := by
  refine ⟨ellipticF_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have hvF : ∀ φ m, E.head ⟨"rubi1", "EllipticF"⟩ [φ, m] = Heads.realEllipticF φ m :=
    (EllipticFHeadHasItsMeaning.real hE).val
  have hdF : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticF"⟩ [φ, m] ↔ Heads.RealEllipticDomain φ m :=
    (EllipticFHeadHasItsMeaning.real hE).dom
  simp [rubi01_01_03_01Rule024OneOverSqrtQuarticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hvF, hdF, K.pow_two,
    K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real,
    pow_four_real, pow_four_defined_iff_true] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨A, hA⟩ : ∃ f : ℝ → ℝ, ∀ v, a + b * v ^ 4 = f v := ⟨_, fun _ => rfl⟩
  have dA : HasDerivAt A (4 * b * t ^ 3) t := by
    rw [show A = fun v => a + b * v ^ 4 from funext fun v => (hA v).symm]
    exact (((hasDerivAt_id' t).fun_pow 4).const_mul _).const_add _ |>.congr_deriv (by simp; ring)
  simp only [hA] at hF ⊢
  obtain ⟨hr, ha, b0⟩ := hcs
  have hba : b * a⁻¹ < 0 :=
    neg_pos.1 (Real.sqrt_pos.1 (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr.2)))
  obtain ⟨h1, h2⟩ := hF
  have h : ∀ᶠ v in 𝓝 t, 0 < A v := h2.mono fun v hv => pos_of_sqrt_ne (ne_zero_of_or_pow_neg_one_defined_real hv id)
  have pA := h.self_of_nhds
  obtain ⟨hqd, q, hq, hq4, hqe⟩ := exists_pow_one_fourth_eq_real (E := E) (neg_pos.2 hba)
  simp only [hqe] at *
  have hb : b = -a * q ^ 4 := by rw [hq4]; field_simp
  have e : ∀ v, A v = a * ((1 - (q * v) ^ 2) * (1 - -1 * (q * v) ^ 2)) := fun v => by
    rw [← hA, hb]; ring
  have p2 : ∀ v, 0 < 1 - -1 * (q * v) ^ 2 := fun v => by
    rw [neg_one_mul, sub_neg_eq_add]; positivity
  have p1 : ∀ v, 0 < A v → 0 < 1 - (q * v) ^ 2 := fun v hv => by
    rw [e] at hv
    exact pos_of_mul_pos_left (pos_of_mul_pos_right hv ha.le) (p2 v).le
  have hle := h.mono fun v hv => neg_one_le_and_le_one_of_sq_eq rfl (p1 v hv).le
  have hl1 := hle.mono fun v hv => hv.1
  have hl2 := hle.mono fun v hv => hv.2
  have hdm : ∀ᶠ v in 𝓝 t, Heads.RealEllipticDomain (Real.arcsin (q * v)) (-1) :=
    hle.mono fun v hv => realEllipticDomain_arcsin hv.1 hv.2 (p2 v)
  have dq : HasDerivAt (fun v => q * v) q t := by simpa using (hasDerivAt_id t).const_mul q
  have dF := hasDerivAt_realEllipticF_comp (g := fun v => Real.arcsin (q * v)) hdm.self_of_nhds (hasDerivAt_arcsin_of_sq (w := fun v => q * v) dq rfl (p1 t pA))
    (by rw [Real.sin_arcsin hl1.self_of_nhds hl2.self_of_nhds])
  refine ⟨by ell_dom h, (dF.const_mul _).congr_deriv ?_⟩
  rw [e, Real.sqrt_mul ha.le, Real.sqrt_mul (p1 t pA).le]
  field_simp

/-- RUBI 1.1.3.1 #22, over ℝ. -/
theorem rubi01_01_03_01Version4_16Rule022OneOverSqrtQuarticBinomialClosedForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01Version4_16Rule022OneOverSqrtQuarticBinomialClosedForm.heads rubi01_01_03_01Version4_16Rule022OneOverSqrtQuarticBinomialClosedForm .real := by
  refine ⟨ellipticF_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have hvF : ∀ φ m, E.head ⟨"rubi1", "EllipticF"⟩ [φ, m] = Heads.realEllipticF φ m :=
    (EllipticFHeadHasItsMeaning.real hE).val
  have hdF : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticF"⟩ [φ, m] ↔ Heads.RealEllipticDomain φ m :=
    (EllipticFHeadHasItsMeaning.real hE).dom
  simp [rubi01_01_03_01Version4_16Rule022OneOverSqrtQuarticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hvF, hdF, K.pow_two,
    K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real,
    pow_four_real, pow_four_defined_iff_true] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨A, hA⟩ : ∃ f : ℝ → ℝ, ∀ v, a + b * v ^ 4 = f v := ⟨_, fun _ => rfl⟩
  have dA : HasDerivAt A (4 * b * t ^ 3) t := by
    rw [show A = fun v => a + b * v ^ 4 from funext fun v => (hA v).symm]
    exact (((hasDerivAt_id' t).fun_pow 4).const_mul _).const_add _ |>.congr_deriv (by simp; ring)
  simp only [hA] at hF ⊢
  obtain ⟨⟨-, hba⟩, ha, b0⟩ := hcs
  obtain ⟨h1, h2⟩ := hF
  have h : ∀ᶠ v in 𝓝 t, 0 < A v := h2.mono fun v hv => pos_of_sqrt_ne (ne_zero_of_or_pow_neg_one_defined_real hv id)
  have pA := h.self_of_nhds
  have hb : 0 < -b := by
    have := mul_neg_of_neg_of_pos hba ha
    rw [inv_mul_cancel_right₀ ha.ne'] at this; linarith
  obtain ⟨hqd, q1, hq1, hq14, hqe1⟩ := exists_pow_one_fourth_eq_real (E := E) hb
  obtain ⟨hpd, p, hp, hp4, hpe⟩ := exists_pow_one_fourth_eq_real (E := E) ha
  simp only [hqe1, hpe, mul_right_comm q1 _ p⁻¹] at *
  have hs : √a = p ^ 2 := by rw [← hp4, show p ^ 4 = (p ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hq : 0 < q1 * p⁻¹ := by positivity
  generalize hq' : q1 * p⁻¹ = q at *
  have hb : b = -a * q ^ 4 := by rw [← hq', ← hp4]; field_simp; linarith
  have e : ∀ v, A v = a * ((1 - (q * v) ^ 2) * (1 - -1 * (q * v) ^ 2)) := fun v => by
    rw [← hA, hb]; ring
  have p2 : ∀ v, 0 < 1 - -1 * (q * v) ^ 2 := fun v => by
    rw [neg_one_mul, sub_neg_eq_add]; positivity
  have p1 : ∀ v, 0 < A v → 0 < 1 - (q * v) ^ 2 := fun v hv => by
    rw [e] at hv
    exact pos_of_mul_pos_left (pos_of_mul_pos_right hv ha.le) (p2 v).le
  have hle := h.mono fun v hv => neg_one_le_and_le_one_of_sq_eq rfl (p1 v hv).le
  have hl1 := hle.mono fun v hv => hv.1
  have hl2 := hle.mono fun v hv => hv.2
  have hdm : ∀ᶠ v in 𝓝 t, Heads.RealEllipticDomain (Real.arcsin (q * v)) (-1) :=
    hle.mono fun v hv => realEllipticDomain_arcsin hv.1 hv.2 (p2 v)
  have dq : HasDerivAt (fun v => q * v) q t := by simpa using (hasDerivAt_id t).const_mul q
  have dF := hasDerivAt_realEllipticF_comp (g := fun v => Real.arcsin (q * v)) hdm.self_of_nhds (hasDerivAt_arcsin_of_sq (w := fun v => q * v) dq rfl (p1 t pA))
    (by rw [Real.sin_arcsin hl1.self_of_nhds hl2.self_of_nhds])
  refine ⟨by ell_dom h, (dF.mul_const _).congr_deriv ?_⟩
  rw [e, Real.sqrt_mul ha.le, Real.sqrt_mul (p1 t pA).le, hs, ← hq']
  have := Real.sqrt_pos.2 (p1 t pA)
  have := Real.sqrt_pos.2 (p2 t)
  rw [← hq'] at *
  field_simp

end

section slit

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F E : 𝕜 → 𝕜 → 𝕜} {DF DE : 𝕜 → 𝕜 → Prop}

/-- Rubi 4.17.3.0 1.1.3.1 #24, in any interpretation with these laws. -/
theorem rubi01_01_03_01Rule024OneOverSqrtQuarticBinomialClosedForm_holds_of_laws [CompleteSpace 𝕜] [CharZero 𝕜] (K : PowerDerivativeLaws I P) (R : EllipticRadicandLaws I P)
    (C : EllipticIntegralDerivativeLaws I F E DF DE) (T : BranchCutPointLaws I) (rd : EllipticFHeadHasItsMeaning I F DF)
    (A : PowerAlgebraLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_03_01Rule024OneOverSqrtQuarticBinomialClosedForm.conditions rubi01_01_03_01Rule024OneOverSqrtQuarticBinomialClosedForm.body rubi01_01_03_01Rule024OneOverSqrtQuarticBinomialClosedForm.result := by
  intro env hcs t hF
  have pow4 : ∀ x, P.pow x 4 = x ^ 4 := fun x => by
    have := K.pow_int x 4
    push_cast at this
    exact this.trans (by norm_cast)
  simp [rubi01_01_03_01Rule024OneOverSqrtQuarticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, rd.val, rd.dom, K.pow_neg_one,
      pow4]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨⟨-, hr1⟩, hr2⟩, ha, b0⟩ := hcs
  obtain ⟨h1, h2⟩ := hF
  have a0 := (R.pos _ ha).2
  -- the only use of `√(-b/a) ≠ 0`: the fourth root of `-b/a` is defined
  have hr : SquareRootDefinedAndNonzero I (-(b * a⁻¹)) := .of_root_ne_zero R hr1 hr2
  obtain ⟨q, q0, -, -, -, hq, hn⟩ := R.exists_fourth_root_pow_eq_zpow A hr.1 hr.2
  have hq1 := hn 1
  have hd := R.defined _ 4⁻¹ hr.1 hr.2
  simp only [Int.cast_one, one_mul, zpow_one] at hq1
  simp only [hq1]
  have hb : b = -(a * q ^ 4) := by rw [← hq]; field_simp
  have k2 := (SquareRootDefinedAndNonzero.of_pos R ha).ne R
  have h : ∀ᶠ v in 𝓝 t, SquareRootDefinedAndNonzero I (1 - (q * v) ^ 2) ∧ SquareRootDefinedAndNonzero I (1 - -1 * (q * v) ^ 2) ∧
      I.root (a + b * v ^ 4) 2 =
        I.root a 2 * (I.root (1 - (q * v) ^ 2) 2 * I.root (1 - -1 * (q * v) ^ 2) 2) := by
    filter_upwards [h1, h2] with v g1 g2
    obtain ⟨g3, g4⟩ := SquareRootDefinedAndNonzero.of_pos_mul R ha
      (show a + b * v ^ 4 = a * ((1 - 1 * (q * v) ^ 2) * (1 + 1 * (q * v) ^ 2)) by rw [hb]; ring)
      (.of_root_ne_zero R g1 (K.ne_zero_of_ne_zero_or_powDefined_neg_one (by simpa using g2)))
    obtain ⟨g5, g6, g7⟩ := T.mul 1 1 _ R.one_pos R.one_pos g3
    rw [g4, g7]
    simp only [one_mul, neg_mul, sub_neg_eq_add] at g5 g6 ⊢
    exact ⟨g5, g6, trivial⟩
  obtain ⟨g1, g2, g3⟩ := C.hasDerivAt_ellipticF_of_arcsin (w := fun v => q * v) (t := t) (h.mono fun v hv => hv.1)
    (h.mono fun v hv => hv.2.1) ((hasDerivAt_id' t).const_mul q)
  obtain ⟨o1, o2, o3⟩ := h.self_of_nhds
  have m1 := o1.ne R
  have m2 := o2.ne R
  refine ⟨⟨⟨⟨(R.pos _ ha).1, .inl a0, .inr hd⟩, .inl ⟨k2, q0⟩⟩, ⟨⟨.inl a0, .inr hd⟩, g1⟩, g2⟩,
    (g3.const_mul _).congr_deriv ?_⟩
  rw [o3]; field_simp

/-- Rubi 4.17.3.0 1.1.3.1 #24, over ℂ. -/
theorem rubi01_01_03_01Rule024OneOverSqrtQuarticBinomialClosedForm_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_03_01Rule024OneOverSqrtQuarticBinomialClosedForm.heads rubi01_01_03_01Rule024OneOverSqrtQuarticBinomialClosedForm .complex :=
  ⟨ellipticF_allHeadsHaveMeaning_complex, fun E hE => rubi01_01_03_01Rule024OneOverSqrtQuarticBinomialClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (EllipticRadicandLaws.complex E) (EllipticIntegralDerivativeLaws.complex E) (BranchCutPointLaws.complex E)
    (EllipticFHeadHasItsMeaning.complex hE) (PowerAlgebraLaws.complex_with_heads E)⟩

end slit

end OSR.Rubi
