module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Toolkit.VariantCoverage
public import OSR.Rubi.Chapter05.Section05_01_06.ProofsAtNegativeCosineIntegralArguments
public import OSR.Rubi.Chapter05.Section05_01_06.ProofsArcsinAtNegativeCosIntegral
public import OSR.Rubi.Chapter05.Section05_01_06.StatedRules014To025
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.ConstantPrimitive
import OSR.Toolkit.InverseSecantSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.ReductionFormula
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

@[expose] public section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem arccos_folded_half_angle {u : ℝ} (hu : |u| ≤ 1) :
    Real.arccos (1 - 2 * u ^ 2) = 2 * |Real.arcsin u| := by
  have hs := Real.sin_arcsin (abs_le.mp hu).1 (abs_le.mp hu).2
  have hsq : Real.sin |Real.arcsin u| ^ 2 = u ^ 2 := by
    rcases le_total 0 (Real.arcsin u) with h | h
    · rw [abs_of_nonneg h, hs]
    · rw [abs_of_nonpos h, Real.sin_neg, hs, neg_sq]
  have hcos : Real.cos (2 * |Real.arcsin u|) = 1 - 2 * u ^ 2 := by
    rw [Real.cos_two_mul', hsq]
    linarith [Real.sin_sq_add_cos_sq |Real.arcsin u|, hsq]
  rw [← hcos, Real.arccos_cos (by positivity)]
  have h := abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin u, Real.arcsin_le_pi_div_two u⟩
  linarith

private theorem real_half_angle_chart {c d t : ℝ} (hc : c ^ 2 = 1) (hd : d ≠ 0)
    (hN : ∀ᶠ v in 𝓝 t, -1 ≤ c + d * v ^ 2 ∧ c + d * v ^ 2 ≤ 1) :
    let k := Real.sqrt (-(c * d) / 2)
    let y := Real.arcsin (k * t)
    let q := (Real.sqrt (1 - (k * t) ^ 2))⁻¹ * k
    0 ≤ -(c * d) / 2 ∧ k ≠ 0 ∧ (-1 ≤ k * t ∧ k * t ≤ 1) ∧
    HasDerivAt (fun v => Real.arcsin (k * v)) q t ∧ q ≠ 0 ∧
    Real.cos y * q = k ∧
    Real.arccos (c + d * t ^ 2) = (1 - c) * Real.pi / 2 + 2 * c * |y| := by
  intro k y q
  have hc' : c = 1 ∨ c = -1 := by rcases sq_eq_one_iff.mp hc with h | h <;> tauto
  have hm : ∀ᶠ v in 𝓝 t, c * (c + d * v ^ 2) ≤ 1 ∧ -1 ≤ c * (c + d * v ^ 2) := by
    filter_upwards [hN] with v hv
    rcases hc' with rfl | rfl <;> constructor <;> simp_all
  have hcd : c * d < 0 := by
    by_contra! h
    have hM : ∀ᶠ v in 𝓝[≠] t, c * (c + d * v ^ 2) ≤ 1 ∧ v ≠ 0 := by
      have h₁ : ∀ᶠ v in 𝓝[≠] t, c * (c + d * v ^ 2) ≤ 1 := nhdsWithin_le_nhds (hm.mono fun _ h => h.1)
      refine h₁.and ?_
      by_cases ht : t = 0
      · subst t; exact self_mem_nhdsWithin
      · exact nhdsWithin_le_nhds (eventually_ne_nhds ht)
    obtain ⟨w, hw, hw0⟩ := hM.exists
    have hw' : c * d * w ^ 2 ≤ 0 := by nlinarith
    have hc0 : c ≠ 0 := by intro hh; simp [hh] at hc
    exact (not_lt_of_ge hw') (mul_pos (lt_of_le_of_ne h (mul_ne_zero hc0 hd).symm) (sq_pos_of_ne_zero hw0))
  have hk : 0 < k := Real.sqrt_pos.2 (by linarith)
  have hk2 : k ^ 2 = -(c * d) / 2 := Real.sq_sqrt (by linarith)
  have hB : ∀ᶠ v in 𝓝 t, -1 ≤ k * v ∧ k * v ≤ 1 := hm.mono fun v h => by
    have hv : (k * v) ^ 2 ≤ 1 := by rw [mul_pow, hk2]; nlinarith [h.2]
    constructor
    · by_contra! hf; nlinarith [mul_pos (show 0 < -1 - k * v by linarith) (show 0 < 1 - k * v by linarith)]
    · by_contra! hf; nlinarith [mul_pos (show 0 < k * v - 1 by linarith) (show 0 < k * v + 1 by linarith)]
  have hlin : HasDerivAt (fun v => k * v) k t := by simpa using (hasDerivAt_id' t).const_mul k
  have hn : 1 - (k * t) ^ 2 ≠ 0 :=
    (InverseFunctionDerivativeLaws.real_with_heads .none).arcsin_ne _ _ t hB hlin hk.ne'
  obtain ⟨hl, hu⟩ := hB.self_of_nhds
  have hl' : -1 < k * t := by refine lt_of_le_of_ne hl ?_; intro h; apply hn; rw [← h]; norm_num
  have hu' : k * t < 1 := by refine lt_of_le_of_ne hu ?_; intro h; apply hn; rw [h]; norm_num
  have hroot : 0 < Real.sqrt (1 - (k * t) ^ 2) := Real.sqrt_pos.2 (by nlinarith [mul_pos (sub_pos.2 hu') (by linarith : 0 < 1 + k * t)])
  refine ⟨by linarith, hk.ne', ⟨hl, hu⟩, (by simpa only [q, one_div, Function.comp_def] using (Real.hasDerivAt_arcsin hl'.ne' hu'.ne).comp t hlin),
    mul_ne_zero (inv_ne_zero hroot.ne') hk.ne', ?_, ?_⟩
  · dsimp [y, q]
    rw [Real.cos_arcsin, ← mul_assoc, mul_inv_cancel₀ hroot.ne', one_mul]
  · have := arccos_folded_half_angle (abs_le.mpr ⟨hl, hu⟩)
    dsimp [y]
    rcases hc' with rfl | rfl
    · rw [show 1 + d * t ^ 2 = 1 - 2 * (k * t) ^ 2 by rw [mul_pow, hk2]; ring, this]
      ring
    · rw [show -1 + d * t ^ 2 = -(1 - 2 * (k * t) ^ 2) by rw [mul_pow, hk2]; ring, Real.arccos_neg, this]
      ring


def halfAngleScale (c : Expr) : Expr :=
  .app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .mul c (.var "d"))) (.pow (.int 2) (.int (-1)))) (.int 2)

def foldedAngle (c : Expr) (asin : Bool) : Expr :=
  let u := .app2 .mul (.app2 .mul (.int 2) c) (.app1 .abs (.var "x"))
  if asin then .app2 .add (.app2 .mul c (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.int (-1)) u)
  else .app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) c))
    (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1))))) u

def signedHalfAngleRule (original : CalculusRule) (c : Expr) (asin squared : Bool) : CalculusRule :=
  let a := .app2 .add (.var "a") (.app2 .mul (.var "b") (foldedAngle c asin))
  { original with
    id := original.id ++ "BySignedHalfAngle"
    shape := .antiderivSubst
    conditions := (if asin then original.conditions.take 1 else []) ++ [.ne (.var "d") (.int 0)]
    excluded := []
    result := .app2 .mul (.pow (halfAngleScale c) (.int (-1))) (.var "I1")
    integrals := [("I1", .app2 .mul (.app1 .cos (.var "x")) (.pow (if squared then .pow a (.int 2) else a) (.int (-1))))]
    substs := [("I1", .app1 .arcsin (.app2 .mul (halfAngleScale c) (.var "x")))] }

/-- Use a signed half-angle coordinate so that the substitution is regular at the fold. -/
def rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormBySignedHalfAngle : CalculusRule :=
  { signedHalfAngleRule rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedForm (.int 1) false false with legacyId := rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormAsPrinted.legacyId }

theorem rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormBySignedHalfAngle_holds_real :
    rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormBySignedHalfAngle.HoldsForAllExponents .real := by
  change SubstitutionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x"
    rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormBySignedHalfAngle.conditions rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormBySignedHalfAngle.body rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormBySignedHalfAngle.result rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormBySignedHalfAngle.integrals rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormBySignedHalfAngle.substs
  refine InterpretationLaws.real.substitution_open_map_near nonzeroDerivativeMapsAreOpen_real fun env hc => ?_
  simp only [rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormBySignedHalfAngle, signedHalfAngleRule, rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedForm, halfAngleScale, foldedAngle, Bool.false_eq_true,
    ite_false, List.nil_append] at hc ⊢
  read_rule at hc ⊢
  simp only [FieldInterpretation.real, one_mul, neg_one_mul, add_neg_cancel, zero_mul, zero_add,
    ← div_eq_mul_inv, neg_mul, mul_one, intValue?_eq_some_iff, Int.cast_ofNat, true_and] at hc ⊢
  let k := Real.sqrt (-env "d" / 2)
  refine ⟨fun v => Real.arcsin (k * v), fun v => (Real.sqrt (1 - (k * v) ^ 2))⁻¹ * k,
    fun _ => k⁻¹, ?_, ?_, fun t ht hN => ?_⟩
  · intro v; simp [k]
  · intro v z; simp [k]
  · obtain ⟨hkR, hk0, hB, hdy, hq, hProduct, hfold⟩ := real_half_angle_chart (c := 1)
      (by norm_num) hc (hN.mono fun _ h => h.1)
    simp only [one_mul, sub_self, mul_one, zero_mul, zero_div, zero_add] at hfold hkR hk0 hB hdy hq hProduct
    change Real.arccos (1 + env "d" * t ^ 2) = 2 * |Real.arcsin (k * t)| at hfold
    refine ⟨hdy, hq, hasDerivAt_const _ _, ⟨hkR, hB⟩, ?_, ?_, hkR, hk0⟩
    · simpa only [← hfold] using ht.2
    · rw [hfold]
      simp only [div_eq_mul_inv, one_mul]
      generalize (env "a" + env "b" * (2 * |Real.arcsin (k * t)|))⁻¹ = F
      rw [mul_right_comm (Real.cos _) F, hProduct, ← mul_assoc, inv_mul_cancel₀ hk0, one_mul]

/-- Use a signed half-angle coordinate so that the substitution is regular at the fold. -/
def rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormBySignedHalfAngle : CalculusRule :=
  { signedHalfAngleRule rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedForm (.int (-1)) false false with legacyId := rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormAsPrinted.legacyId }

theorem rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormBySignedHalfAngle_holds_real :
    rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormBySignedHalfAngle.HoldsForAllExponents .real := by
  change SubstitutionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x"
    rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormBySignedHalfAngle.conditions rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormBySignedHalfAngle.body rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormBySignedHalfAngle.result rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormBySignedHalfAngle.integrals rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormBySignedHalfAngle.substs
  refine InterpretationLaws.real.substitution_open_map_near nonzeroDerivativeMapsAreOpen_real fun env hc => ?_
  simp only [rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormBySignedHalfAngle, signedHalfAngleRule, rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedForm, halfAngleScale, foldedAngle, Bool.false_eq_true,
    ite_false, List.nil_append] at hc ⊢
  read_rule at hc ⊢
  simp only [FieldInterpretation.real, one_mul, neg_one_mul, add_neg_cancel, zero_mul, zero_add, neg_neg, mul_neg_one,
    ← div_eq_mul_inv, neg_mul, mul_one, intValue?_eq_some_iff, Int.cast_ofNat, true_and] at hc ⊢
  let k := Real.sqrt (env "d" / 2)
  refine ⟨fun v => Real.arcsin (k * v), fun v => (Real.sqrt (1 - (k * v) ^ 2))⁻¹ * k,
    fun _ => k⁻¹, ?_, ?_, fun t ht hN => ?_⟩
  · intro v; simp [k]
  · intro v z; simp [k]
  · obtain ⟨hkR, hk0, hB, hdy, hq, hProduct, hfold⟩ := real_half_angle_chart (c := -1)
      (by norm_num) hc (hN.mono fun _ h => h.1)
    simp only [neg_one_mul, neg_neg] at hkR hk0 hB hdy hq hProduct hfold
    change Real.arccos (-1 + env "d" * t ^ 2) = (1 - -1) * Real.pi / 2 + 2 * -1 * |Real.arcsin (k * t)| at hfold
    simp only [sub_eq_add_neg, neg_neg, mul_neg_one, neg_mul, div_eq_mul_inv, mul_assoc] at hfold ⊢
    refine ⟨hdy, hq, hasDerivAt_const _ _, ⟨hkR, hB⟩, ?_, ?_, hkR, hk0⟩
    · simpa only [← hfold] using ht.2
    · rw [hfold]
      simp only [div_eq_mul_inv, one_mul]
      generalize (env "a" + env "b" * ((1 + 1) * (Real.pi * 2⁻¹) + -(2 * |Real.arcsin (k * t)|)))⁻¹ = F
      simp only [sub_eq_add_neg] at hProduct
      rw [← mul_assoc (Real.cos _) F, mul_right_comm (Real.cos _) F, hProduct, ← mul_assoc, inv_mul_cancel₀ hk0, one_mul]


/-- Use a signed half-angle coordinate so that the substitution is regular at the fold. -/
def rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormBySignedHalfAngle : CalculusRule :=
  { signedHalfAngleRule rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedForm (.int (1)) false true with legacyId := rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAsPrinted.legacyId }

theorem rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormBySignedHalfAngle_holds_real :
    rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormBySignedHalfAngle.HoldsForAllExponents .real := by
  change SubstitutionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x"
    rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormBySignedHalfAngle.conditions rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormBySignedHalfAngle.body rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormBySignedHalfAngle.result rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormBySignedHalfAngle.integrals rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormBySignedHalfAngle.substs
  refine InterpretationLaws.real.substitution_open_map_near nonzeroDerivativeMapsAreOpen_real fun env hc => ?_
  simp only [rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormBySignedHalfAngle, signedHalfAngleRule, rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedForm, halfAngleScale, foldedAngle, Bool.false_eq_true,
    ite_false, List.nil_append] at hc ⊢
  read_rule at hc ⊢
  simp only [FieldInterpretation.real, one_mul, neg_one_mul, add_neg_cancel, zero_mul, zero_add,
    ← div_eq_mul_inv, neg_mul, mul_one, intValue?_eq_some_iff, Int.cast_ofNat, true_and] at hc ⊢
  let k := Real.sqrt (-env "d" / 2)
  refine ⟨fun v => Real.arcsin (k * v), fun v => (Real.sqrt (1 - (k * v) ^ 2))⁻¹ * k,
    fun _ => k⁻¹, ?_, ?_, fun t ht hN => ?_⟩
  · intro v; simp [k]
  · intro v z; simp [k]
  · obtain ⟨hkR, hk0, hB, hdy, hq, hProduct, hfold⟩ := real_half_angle_chart (c := 1)
      (by norm_num) hc (hN.mono fun _ h => h.1)
    simp only [one_mul, sub_self, mul_one, zero_mul, zero_div, zero_add] at hfold hkR hk0 hB hdy hq hProduct
    change Real.arccos (1 + env "d" * t ^ 2) = 2 * |Real.arcsin (k * t)| at hfold
    refine ⟨hdy, hq, hasDerivAt_const _ _, ⟨hkR, hB⟩, ?_, ?_, hkR, hk0⟩
    · simpa only [← hfold] using ht.2
    · rw [hfold]
      simp only [div_eq_mul_inv, one_mul]
      generalize ((env "a" + env "b" * (2 * |Real.arcsin (k * t)|)) ^ 2)⁻¹ = F
      rw [mul_right_comm (Real.cos _) F, hProduct, ← mul_assoc, inv_mul_cancel₀ hk0, one_mul]


/-- Use a signed half-angle coordinate so that the substitution is regular at the fold. -/
def rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormBySignedHalfAngle : CalculusRule :=
  { signedHalfAngleRule rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedForm (.int (-1)) false true with legacyId := rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAsPrinted.legacyId }

theorem rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormBySignedHalfAngle_holds_real :
    rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormBySignedHalfAngle.HoldsForAllExponents .real := by
  change SubstitutionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x"
    rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormBySignedHalfAngle.conditions rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormBySignedHalfAngle.body rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormBySignedHalfAngle.result rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormBySignedHalfAngle.integrals rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormBySignedHalfAngle.substs
  refine InterpretationLaws.real.substitution_open_map_near nonzeroDerivativeMapsAreOpen_real fun env hc => ?_
  simp only [rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormBySignedHalfAngle, signedHalfAngleRule, rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedForm, halfAngleScale, foldedAngle, Bool.false_eq_true,
    ite_false, List.nil_append] at hc ⊢
  read_rule at hc ⊢
  simp only [FieldInterpretation.real, one_mul, neg_one_mul, add_neg_cancel, zero_mul, zero_add, neg_neg, mul_neg_one,
    ← div_eq_mul_inv, neg_mul, mul_one, intValue?_eq_some_iff, Int.cast_ofNat, true_and] at hc ⊢
  let k := Real.sqrt (env "d" / 2)
  refine ⟨fun v => Real.arcsin (k * v), fun v => (Real.sqrt (1 - (k * v) ^ 2))⁻¹ * k,
    fun _ => k⁻¹, ?_, ?_, fun t ht hN => ?_⟩
  · intro v; simp [k]
  · intro v z; simp [k]
  · obtain ⟨hkR, hk0, hB, hdy, hq, hProduct, hfold⟩ := real_half_angle_chart (c := -1)
      (by norm_num) hc (hN.mono fun _ h => h.1)
    simp only [neg_one_mul, neg_neg] at hkR hk0 hB hdy hq hProduct hfold
    change Real.arccos (-1 + env "d" * t ^ 2) = (1 - -1) * Real.pi / 2 + 2 * -1 * |Real.arcsin (k * t)| at hfold
    simp only [sub_eq_add_neg, neg_neg, mul_neg_one, neg_mul, div_eq_mul_inv, mul_assoc] at hfold ⊢
    refine ⟨hdy, hq, hasDerivAt_const _ _, ⟨hkR, hB⟩, ?_, ?_, hkR, hk0⟩
    · simpa only [← hfold] using ht.2
    · rw [hfold]
      simp only [div_eq_mul_inv, one_mul]
      generalize ((env "a" + env "b" * ((1 + 1) * (Real.pi * 2⁻¹) + -(2 * |Real.arcsin (k * t)|))) ^ 2)⁻¹ = F
      simp only [sub_eq_add_neg] at hProduct
      rw [← mul_assoc (Real.cos _) F, mul_right_comm (Real.cos _) F, hProduct, ← mul_assoc, inv_mul_cancel₀ hk0, one_mul]


/-- Use a signed half-angle coordinate so that the substitution is regular at the fold. -/
def rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormBySignedHalfAngle : CalculusRule :=
  { signedHalfAngleRule rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedForm (.var "c") true false with legacyId := rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted.legacyId }

theorem rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormBySignedHalfAngle_holds_real :
    rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormBySignedHalfAngle.HoldsForAllExponents .real := by
  change SubstitutionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x"
    rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormBySignedHalfAngle.conditions rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormBySignedHalfAngle.body rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormBySignedHalfAngle.result rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormBySignedHalfAngle.integrals rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormBySignedHalfAngle.substs
  refine InterpretationLaws.real.substitution_open_map_near nonzeroDerivativeMapsAreOpen_real fun env hc => ?_
  simp only [rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormBySignedHalfAngle, signedHalfAngleRule, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedForm, halfAngleScale, foldedAngle, Bool.true_eq_false, Bool.false_eq_true,
    ite_true, ite_false, List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append] at hc ⊢
  read_rule at hc ⊢
  simp only [FieldInterpretation.real, one_mul, neg_one_mul, add_neg_cancel, zero_mul, zero_add,
    ← div_eq_mul_inv, neg_mul, mul_one, intValue?_eq_some_iff, Int.cast_ofNat, true_and] at hc ⊢
  let k := Real.sqrt (-(env "c" * env "d") / 2)
  refine ⟨fun v => Real.arcsin (k * v), fun v => (Real.sqrt (1 - (k * v) ^ 2))⁻¹ * k,
    fun _ => k⁻¹, ?_, ?_, fun t ht hN => ?_⟩
  · intro v; simp [k]
  · intro v z; simp [k]
  · obtain ⟨hkR, hk0, hB, hdy, hq, hProduct, hcFold⟩ := real_half_angle_chart
      (c := env "c") hc.1 hc.2 (hN.mono fun _ h => h.1)
    have hfold : Real.arcsin (env "c" + env "d" * t ^ 2) = env "c" * (Real.pi / 2) + -(2 * env "c" * |Real.arcsin (k * t)|) := by
      rw [Real.arcsin_eq_pi_div_two_sub_arccos, hcFold]
      dsimp [k]
      ring
    refine ⟨hdy, hq, hasDerivAt_const _ _, ⟨hkR, hB⟩, ?_, ?_, hkR, hk0⟩
    · simpa only [← hfold] using ht.2
    · rw [hfold]
      simp only [div_eq_mul_inv, one_mul]
      generalize (env "a" + env "b" * (env "c" * (Real.pi * 2⁻¹) + -(2 * env "c" * |Real.arcsin (k * t)|)))⁻¹ = F
      rw [mul_right_comm (Real.cos _) F, hProduct, ← mul_assoc, inv_mul_cancel₀ hk0, one_mul]


/-- Use a signed half-angle coordinate so that the substitution is regular at the fold. -/
def rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormBySignedHalfAngle : CalculusRule :=
  { signedHalfAngleRule rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedForm (.var "c") true true with legacyId := rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted.legacyId }

theorem rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormBySignedHalfAngle_holds_real :
    rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormBySignedHalfAngle.HoldsForAllExponents .real := by
  change SubstitutionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x"
    rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormBySignedHalfAngle.conditions rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormBySignedHalfAngle.body rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormBySignedHalfAngle.result rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormBySignedHalfAngle.integrals rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormBySignedHalfAngle.substs
  refine InterpretationLaws.real.substitution_open_map_near nonzeroDerivativeMapsAreOpen_real fun env hc => ?_
  simp only [rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormBySignedHalfAngle, signedHalfAngleRule, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedForm, halfAngleScale, foldedAngle, Bool.true_eq_false, Bool.false_eq_true,
    ite_true, ite_false, List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append] at hc ⊢
  read_rule at hc ⊢
  simp only [FieldInterpretation.real, one_mul, neg_one_mul, add_neg_cancel, zero_mul, zero_add,
    ← div_eq_mul_inv, neg_mul, mul_one, intValue?_eq_some_iff, Int.cast_ofNat, true_and] at hc ⊢
  let k := Real.sqrt (-(env "c" * env "d") / 2)
  refine ⟨fun v => Real.arcsin (k * v), fun v => (Real.sqrt (1 - (k * v) ^ 2))⁻¹ * k,
    fun _ => k⁻¹, ?_, ?_, fun t ht hN => ?_⟩
  · intro v; simp [k]
  · intro v z; simp [k]
  · obtain ⟨hkR, hk0, hB, hdy, hq, hProduct, hcFold⟩ := real_half_angle_chart
      (c := env "c") hc.1 hc.2 (hN.mono fun _ h => h.1)
    have hfold : Real.arcsin (env "c" + env "d" * t ^ 2) = env "c" * (Real.pi / 2) + -(2 * env "c" * |Real.arcsin (k * t)|) := by
      rw [Real.arcsin_eq_pi_div_two_sub_arccos, hcFold]
      dsimp [k]
      ring
    refine ⟨hdy, hq, hasDerivAt_const _ _, ⟨hkR, hB⟩, ?_, ?_, hkR, hk0⟩
    · simpa only [← hfold] using ht.2
    · rw [hfold]
      simp only [div_eq_mul_inv, one_mul]
      generalize ((env "a" + env "b" * (env "c" * (Real.pi * 2⁻¹) + -(2 * env "c" * |Real.arcsin (k * t)|))) ^ 2)⁻¹ = F
      rw [mul_right_comm (Real.cos _) F, hProduct, ← mul_assoc, inv_mul_cancel₀ hk0, one_mul]

/-- The stationary angle has a constant source value. -/
def stationaryHalfAngleRule (r : CalculusRule) : CalculusRule :=
  { r with
    id := r.id ++ "AtZeroQuadraticCoefficient"
    excluded := []
    conditions := r.conditions ++ [.eq (.var "d") (.int 0)]
    result := .app2 .mul (.var "x") r.body }

private def halfAngleCoverageSample (s : String) : ℝ :=
  if s = "b" ∨ s = "d" then 0 else 1

local macro "half_angle_constant" v:ident a:ident b:ident : tactic => `(tactic|
  (change ($v).HoldsOnDomain FieldInterpretation.real PowerExtension.real
      (DefinedWithPowers _ _) (ConditionHoldsWithPowers _ _) ($v).body
   apply holds_constant_body_primitive rfl
   · intro env t hD
     exact ⟨trivial, hD⟩
   · intro env hc w t
     have hz := hc (.eq (.var "d") (.int 0)) (by simp [$v:ident, stationaryHalfAngleRule, $a:ident, $b:ident])
     have h0 : env "d" = 0 := by simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real] using hz
     simp [$v:ident, stationaryHalfAngleRule, $a:ident, $b:ident, evalWithPowers, Function.update, h0]
   · intro env t
     simp [$v:ident, stationaryHalfAngleRule, $a:ident, $b:ident, evalWithPowers, Function.update]))

set_option linter.unnecessarySimpa false in

local macro "cover_half_angle" a:ident s:ident z:ident b:ident h:ident oh:ident : tactic => `(tactic|
  (refine ⟨by simp, by decide, ?_, ?_⟩
   · obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real $h:ident (by
       simp [AllHeadsHaveMeaning, $h:ident, $oh:ident, Heads.cosIntegral, Heads.sinIntegral])
     refine ⟨E, halfAngleCoverageSample, 0, hE, ?_, ?_⟩
     · norm_num [CoverageReading.real, $a:ident, $b:ident, halfAngleCoverageSample, ConditionHoldsWithPowers,
         DefinedWithPowers, evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
         PowerExtension.realWithHeads, PowerExtension.real, Real.rpow_two, intValue?_eq_some_iff]
     · exact Filter.Eventually.of_forall fun v => by
         norm_num [CoverageReading.real, $a:ident, $b:ident, halfAngleCoverageSample, DefinedWithPowers, evalWithPowers,
           Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
           PowerExtension.realWithHeads, PowerExtension.real, Real.rpow_two, intValue?_eq_some_iff]
   · intro E _
     apply CoverageReading.coversAt_of_eq_or_ne (fun env => env "d")
     · intro env t h hz
       refine ⟨?_, h.2⟩
       have hh := h.1
       simp [CoverageReading.real, $z:ident, stationaryHalfAngleRule, $a:ident, $b:ident, List.take_succ_cons, List.take_zero, ConditionHoldsWithPowers,
         DefinedWithPowers, evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, hz] at hh ⊢
       try exact hh
     · intro env t h hz
       refine ⟨?_, h.2⟩
       have hh := h.1
       simp [CoverageReading.real, $s:ident, signedHalfAngleRule, $a:ident, $b:ident, ConditionHoldsWithPowers,
         DefinedWithPowers, evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, hz] at hh ⊢
       try exact hh))

theorem rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted_covered_by_variants_real :
    rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted.CoveredByVariants rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted.heads [rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAtConstantAngle, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormBySignedHalfAngle] .real := by
  cover_half_angle rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormBySignedHalfAngle rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAtConstantAngle rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedForm rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted.heads rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedForm.heads

def rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormAtZeroQuadraticCoefficient : CalculusRule :=
  { stationaryHalfAngleRule rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormAsPrinted with id := rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedForm.id ++ "AtZeroQuadraticCoefficient" }

theorem rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormAtZeroQuadraticCoefficient_holds_real : rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormAtZeroQuadraticCoefficient.HoldsForAllExponents .real := by
  half_angle_constant rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormAtZeroQuadraticCoefficient rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormAsPrinted rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedForm

theorem rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormAsPrinted_covered_by_variants_real :
    rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormAsPrinted.CoveredByVariants rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormAsPrinted.heads [rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormAtZeroQuadraticCoefficient, rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormBySignedHalfAngle] .real := by
  cover_half_angle rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormAsPrinted rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormBySignedHalfAngle rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormAtZeroQuadraticCoefficient rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedForm rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormAsPrinted.heads rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedForm.heads

def rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormAtZeroQuadraticCoefficient : CalculusRule :=
  { stationaryHalfAngleRule rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormAsPrinted with id := rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedForm.id ++ "AtZeroQuadraticCoefficient" }

theorem rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormAtZeroQuadraticCoefficient_holds_real : rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormAtZeroQuadraticCoefficient.HoldsForAllExponents .real := by
  half_angle_constant rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormAtZeroQuadraticCoefficient rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormAsPrinted rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedForm

theorem rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormAsPrinted_covered_by_variants_real :
    rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormAsPrinted.CoveredByVariants rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormAsPrinted.heads [rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormAtZeroQuadraticCoefficient, rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormBySignedHalfAngle] .real := by
  cover_half_angle rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormAsPrinted rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormBySignedHalfAngle rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormAtZeroQuadraticCoefficient rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedForm rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormAsPrinted.heads rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedForm.heads

theorem rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted_covered_by_variants_real :
    rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted.CoveredByVariants rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted.heads [rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAtConstantAngle, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormBySignedHalfAngle] .real := by
  cover_half_angle rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormBySignedHalfAngle rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAtConstantAngle rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedForm rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted.heads rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedForm.heads

def rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAtZeroQuadraticCoefficient : CalculusRule :=
  { stationaryHalfAngleRule rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAsPrinted with id := rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedForm.id ++ "AtZeroQuadraticCoefficient" }

theorem rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAtZeroQuadraticCoefficient_holds_real : rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAtZeroQuadraticCoefficient.HoldsForAllExponents .real := by
  half_angle_constant rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAtZeroQuadraticCoefficient rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAsPrinted rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedForm

theorem rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAsPrinted_covered_by_variants_real :
    rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAsPrinted.CoveredByVariants rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAsPrinted.heads [rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAtZeroQuadraticCoefficient, rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormBySignedHalfAngle] .real := by
  cover_half_angle rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAsPrinted rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormBySignedHalfAngle rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAtZeroQuadraticCoefficient rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedForm rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAsPrinted.heads rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedForm.heads

def rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAtZeroQuadraticCoefficient : CalculusRule :=
  { stationaryHalfAngleRule rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAsPrinted with id := rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedForm.id ++ "AtZeroQuadraticCoefficient" }

theorem rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAtZeroQuadraticCoefficient_holds_real : rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAtZeroQuadraticCoefficient.HoldsForAllExponents .real := by
  half_angle_constant rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAtZeroQuadraticCoefficient rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAsPrinted rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedForm

theorem rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAsPrinted_covered_by_variants_real :
    rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAsPrinted.CoveredByVariants rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAsPrinted.heads [rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAtZeroQuadraticCoefficient, rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormBySignedHalfAngle] .real := by
  cover_half_angle rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAsPrinted rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormBySignedHalfAngle rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAtZeroQuadraticCoefficient rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedForm rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAsPrinted.heads rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedForm.heads

end OSR.Rubi
