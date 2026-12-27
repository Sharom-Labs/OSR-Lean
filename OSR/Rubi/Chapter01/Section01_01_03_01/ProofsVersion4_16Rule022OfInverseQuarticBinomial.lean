module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_01.StatedRules023To026AndVersion4_16Rule022
public import OSR.Toolkit.RuleApplicability
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter01.Section01_01_03_01.ProofsRules023To024AndVersion4_16Rule022OfSqrtQuarticBinomialInClosedForm -- shake: keep (proof discovery)
import OSR.Toolkit.EllipticReal
import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! The older inverse-quartic rule uses a ratio of positive fourth roots. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Both arcsine radicands stay on their principal branches wherever the inverse quartic square root is defined. -/
theorem rubi01_01_03_01Version4_16Rule022OneOverSqrtQuarticBinomialClosedForm_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01Version4_16Rule022OneOverSqrtQuarticBinomialClosedForm.heads
      rubi01_01_03_01Version4_16Rule022OneOverSqrtQuarticBinomialClosedForm .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨ellipticF_allHeadsHaveMeaning_complex, fun E hE env hcs t hF => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have K := PowerDerivativeLaws.complexWithHeads E
  have R := EllipticRadicandLaws.complex E
  have T := BranchCutPointLaws.complex E
  have C := EllipticIntegralDerivativeLaws.complex E
  have H := EllipticFHeadHasItsMeaning.complex hE
  have L := PowerAlgebraLaws.complex_with_heads E
  have pow4 : ∀ x : ℂ, P.pow x 4 = x ^ 4 := fun x => by
    have h := K.pow_int x 4
    push_cast at h
    exact h.trans (by norm_cast)
  simp [rubi01_01_03_01Version4_16Rule022OneOverSqrtQuarticBinomialClosedForm,
    ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, H.val, H.dom, K.pow_neg_one, pow4, List.mem_cons, List.not_mem_nil,
    P, intValue?_neg_one_complex, intValue?_two_complex, pow_four_defined_iff_true] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨-, hba⟩, ha, -⟩ := hcs
  have ha' : I.lt 0 a := ⟨rfl, ha.2⟩
  have a0 := (R.pos _ ha').2
  have hb : I.lt 0 (-b) := by
    change (b * a⁻¹).im = 0 ∧ (0 : ℂ).im = 0 ∧ (b * a⁻¹).re < (0 : ℂ).re at hba
    change (0 : ℂ).im = 0 ∧ a.im = 0 ∧ (0 : ℂ).re < a.re at ha'
    change (0 : ℂ).im = 0 ∧ (-b).im = 0 ∧ (0 : ℂ).re < (-b).re
    have he : b = a * (b * a⁻¹) := by rw [mul_left_comm, mul_inv_cancel₀ a0, mul_one]
    simp only [Complex.zero_im, Complex.zero_re, Complex.neg_im, Complex.neg_re] at *
    have hi : b.im = 0 := by rw [he, Complex.mul_im, hba.1, ha'.2.1]; ring
    have hr : b.re = a.re * (b * a⁻¹).re := by
      conv_lhs => rw [he]
      rw [Complex.mul_re, ha'.2.1, zero_mul, sub_zero]
    exact ⟨trivial, by simp [hi], by rw [hr]; exact neg_pos.mpr (mul_neg_of_pos_of_neg ha'.2.2 hba.2.2)⟩
  obtain ⟨p, p0, hp, -, -, hp4, hpe⟩ := R.exists_fourth_root_pow_eq_zpow L (R.pos _ ha').1 a0
  obtain ⟨n, n0, -, -, -, hn4, hne⟩ := R.exists_fourth_root_pow_eq_zpow L (R.pos _ hb).1 (R.pos _ hb).2
  have hpa := R.defined _ (4⁻¹ : ℂ) (R.pos _ ha').1 a0
  have hpn := R.defined _ (4⁻¹ : ℂ) (R.pos _ hb).1 (R.pos _ hb).2
  have ep : (PowerExtension.complexWithHeads E).pow a (4⁻¹ : ℂ) = p := by simpa using hpe 1
  have en : (PowerExtension.complexWithHeads E).pow (-b) (4⁻¹ : ℂ) = n := by simpa using hne 1
  let q := n * p⁻¹
  have he (v : ℂ) : a + b * v ^ 4 = a * ((1 - 1 * (q * v) ^ 2) * (1 + 1 * (q * v) ^ 2)) := by
    rw [show b = -(n ^ 4) by linear_combination -hn4, hp4]
    dsimp [q]
    field_simp [p0]
    ring
  obtain ⟨h1, h2⟩ := hF
  have h : ∀ᶠ v in 𝓝 t, SquareRootDefinedAndNonzero I (1 - (q * v) ^ 2) ∧
      SquareRootDefinedAndNonzero I (1 - -1 * (q * v) ^ 2) ∧
      I.root (a + b * v ^ 4) 2 =
        I.root a 2 * (I.root (1 - (q * v) ^ 2) 2 * I.root (1 - -1 * (q * v) ^ 2) 2) := by
    filter_upwards [h1, h2] with v g1 g2
    obtain ⟨g3, g4⟩ := SquareRootDefinedAndNonzero.of_pos_mul R ha' (he v)
      (.of_root_ne_zero R g1 (K.ne_zero_of_ne_zero_or_powDefined_neg_one g2))
    obtain ⟨g5, g6, g7⟩ := T.mul 1 1 _ R.one_pos R.one_pos g3
    rw [g4, g7]
    simp only [one_mul, neg_mul, sub_neg_eq_add] at g5 g6 ⊢
    exact ⟨g5, g6, rfl⟩
  obtain ⟨d1, d2, d3⟩ := C.hasDerivAt_ellipticF_of_arcsin (w := fun v => q * v) (t := t)
    (h.mono fun v hv => hv.1) (h.mono fun v hv => hv.2.1) ((hasDerivAt_id' t).const_mul q)
  obtain ⟨s1, s2, hs⟩ := h.self_of_nhds
  simp only [ep, en, mul_right_comm n _ p⁻¹]
  constructor
  · exact ⟨⟨⟨⟨Or.inr hpn, Or.inr hpa, Or.inl p0⟩, d1⟩, d2⟩, ⟨Or.inr hpa, Or.inr hpn⟩, Or.inl ⟨p0, n0⟩⟩
  · simp only [← mul_inv]
    refine (d3.mul_const (n * p)⁻¹).congr_deriv ?_
    have hh : (FieldInterpretation.complex.withHeadInterpretation E).root (a + b * t ^ 4) 2 = _ := hs
    rw [hh, hp]
    dsimp [q]
    field_simp [p0, n0, s1.ne R, s2.ne R]
    exact congrArg (1 / ·) (mul_comm _ _)

private def legacyQuarticSample (s : String) : ℂ := if s = "b" then -1 else 1

theorem rubi01_01_03_01Version4_16Rule022OneOverSqrtQuarticBinomialClosedForm_applies_complex :
    ∃ env, RuleAppliesAt FieldInterpretation.complex rubi01_01_03_01Version4_16Rule022OneOverSqrtQuarticBinomialClosedForm env 0 := by
  refine ⟨legacyQuarticSample, ?_, ?_⟩
  · norm_num [rubi01_01_03_01Version4_16Rule022OneOverSqrtQuarticBinomialClosedForm, legacyQuarticSample,
      Condition.Holds, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex]
  · have h : ContinuousAt (fun x : ℂ => 1 + -1 * x ^ 4) 0 := by fun_prop
    have h1 : (1 + -1 * (0 : ℂ) ^ 4) ∈ Complex.slitPlane := by simp [Complex.mem_slitPlane_iff]
    filter_upwards [h (Complex.isOpen_slitPlane.mem_nhds h1)] with x hx
    change 1 + -1 * x ^ 4 ∈ Complex.slitPlane at hx
    simp only [neg_one_mul] at hx
    have hx0 := Heads.sqrt_ne_zero_of_mem_slitPlane hx
    norm_num [rubi01_01_03_01Version4_16Rule022OneOverSqrtQuarticBinomialClosedForm, legacyQuarticSample,
      Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex,
      show intValue? (4 : ℂ) = some 4 from (intValue?_eq_some_iff _ _).mpr (by norm_num), hx, hx0]

end OSR.Rubi
