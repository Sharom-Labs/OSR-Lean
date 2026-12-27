module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_01.ProofsRule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm
public import OSR.Toolkit.RuleApplicability
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OSR.FractionalPower.WithExt
import OSR.Toolkit.Elliptic
import OSR.Toolkit.EllipticReal

@[expose] public section
noncomputable section

/-! Real elliptic form for the quadratic weight of an exterior quartic divided by `d + e x²`. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The same real amplitude as the unweighted rational rule; the first-kind term cancels. -/
def rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormRealForm : CalculusRule :=
  let a := Expr.var "a"
  let d := Expr.var "d"
  let e := Expr.var "e"
  let x := Expr.var "x"
  let p := Expr.app2 .mul e (.pow d (.int (-1)))
  let root := fun u => Expr.app2 .root u (.int 2)
  let R := root (.app2 .add (.int (-1)) (.app2 .mul p (.pow x (.int 2))))
  let S := root (.app2 .add (.int 1) (.app2 .mul p (.pow x (.int 2))))
  let W := root (.app2 .mul (.int (-1)) a)
  let inv := fun u => Expr.pow u (.int (-1))
  let φ := Expr.app1 .arcsin (rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormRealForm.sine)
  let E := Expr.head ⟨"rubi1", "EllipticE"⟩ (.args [φ, inv (.int 2)])
  let P := Expr.app2 .mul E (inv (.app2 .mul (.app2 .mul (.app2 .mul (root (.int 2)) e) (root p)) W))
  let Q := Expr.app2 .mul R (inv (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) e) p) x) (.app2 .mul W S)))
  { rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm with id := rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.id ++ "RealForm", result := .app2 .sub P Q }

def rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormRealForm.heads : List HeadSemantics := [Heads.ellipticE]

theorem rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormRealForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormRealForm.heads rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormRealForm .real := by
  refine ⟨ellipticE_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have hf := EllipticEHeadHasItsMeaning.real hE
  have hv : ∀ φ m, E.head ⟨"rubi1", "EllipticE"⟩ [φ, m] = Heads.realEllipticE φ m := hf.val
  have hd : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticE"⟩ [φ, m] ↔ Heads.RealEllipticEDomain φ m := hf.dom
  simp [rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormRealForm, rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormRealForm.sine, rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormRealForm.radicand,
    ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    hv, hd, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
    intValue?_two_real, intValue?_neg_one_real, pow_four_real, pow_four_defined_iff_true] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨hab, ha, -, ⟨-, hp⟩, d0, e0⟩ := hcs
  obtain ⟨hF1, hF2⟩ := hF
  obtain ⟨p, hpe⟩ : ∃ p, e * d⁻¹ = p := ⟨_, rfl⟩
  have he : e = d * p := by rw [← hpe]; field_simp
  have hc : c = -a * p ^ 2 := by
    have : d ^ 2 * (c + a * p ^ 2) = 0 := by rw [he] at hab; linear_combination hab
    linarith [(mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 d0)]
  simp only [hpe] at hp ⊢
  have e1 : ∀ v, a + c * v ^ 4 = -a * ((-1 + p * v ^ 2) * (1 + p * v ^ 2)) := fun v => by
    rw [hc]; ring
  have near : ∀ᶠ v in 𝓝 t, 1 < p * v ^ 2 := by
    filter_upwards [hF1, hF2] with v h1 h2
    have h3 : 0 < a + c * v ^ 4 := pos_of_sqrt_ne fun h =>
      ne_zero_of_or_pow_neg_one_defined_real h2 (fun h => mul_ne_zero h.1 h.2) (by rw [h, mul_zero])
    rw [e1] at h3
    have h4 : 0 < 1 + p * v ^ 2 := by positivity
    have h5 := pos_of_mul_pos_left (pos_of_mul_pos_right h3 (by linarith)) h4.le
    linarith
  have ht := near.self_of_nhds
  have hq := Real.sqrt_pos.2 hp
  have hA := Real.sqrt_pos.2 (neg_pos.2 ha)
  have hn (v : ℝ) : 0 < 1 + p * v ^ 2 := by positivity
  have h0 : ∀ᶠ v in 𝓝 t, v ≠ 0 := near.mono fun v hv h => by rw [h] at hv; norm_num at hv
  have r1 : ∀ v, √(-1 + p * v ^ 2) * (v⁻¹ * (√p)⁻¹) = √(-1 + p * v ^ 2) * (√p * v)⁻¹ :=
    fun v => by rw [mul_inv, mul_comm v⁻¹]
  simp only [r1]
  refine ⟨?_, ?_⟩
  · have dom := near.mono fun _ h => h.le
    have dl := near.mono fun _ h => (Section01_02_02_01.hasDerivAt_elliptic_at_arcsin_sqrt_amplitude hp h).1.1
    have du := near.mono fun _ h => (Section01_02_02_01.hasDerivAt_elliptic_at_arcsin_sqrt_amplitude hp h).1.2
    have dd : ¬d = 0 ∨ (PowerExtension.realWithHeads E).powDefined d (-1) := Or.inl d0
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ⟨⟨dd, hp.le⟩, ha.le⟩, Or.inl ⟨⟨e0, hq.ne'⟩, hA.ne'⟩⟩
      refine ⟨?_, Filter.Eventually.of_forall fun _ => Or.inl (by norm_num)⟩
      exact ⟨⟨⟨dd, dom⟩, ⟨dd, hp.le⟩, h0.mono fun _ h => Or.inl ⟨hq.ne', h⟩⟩, dl, du⟩
    · exact ⟨⟨dd, dom⟩, ⟨dd, ha.le, dd, Filter.Eventually.of_forall fun v => (hn v).le⟩,
        h0.mono fun v h => Or.inl ⟨⟨⟨e0, d0⟩, h⟩, hA.ne', (Real.sqrt_pos.2 (hn v)).ne'⟩⟩
  · have hr : 0 < -1 + p * t ^ 2 := by linarith
    have r0 := (Real.sqrt_pos.2 hr).ne'
    have s0 := (Real.sqrt_pos.2 (hn t)).ne'
    have t0 := h0.self_of_nhds
    have w0 := (Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)).ne'
    have dR : HasDerivAt (fun v => -1 + p * v ^ 2) (p * (2 * t)) t :=
      (((hasDerivAt_pow 2 t).const_mul p).const_add (-1)).congr_deriv (by simp)
    have dS : HasDerivAt (fun v => 1 + p * v ^ 2) (p * (2 * t)) t :=
      (((hasDerivAt_pow 2 t).const_mul p).const_add 1).congr_deriv (by simp)
    have dQ := ((dR.sqrt hr.ne').fun_mul ((dS.sqrt (hn t).ne').fun_inv s0)).fun_mul (hasDerivAt_inv t0)
    have dE := (Section01_02_02_01.hasDerivAt_elliptic_at_arcsin_sqrt_amplitude hp ht).2.2.2
    have g := ((dE.const_mul (√2 * e * √p * √(-a))⁻¹).sub
      (dQ.const_mul (2 * e * p * √(-a))⁻¹))
    refine (g.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => ?_)).congr_deriv ?_
    · simp only [Pi.sub_apply]
      have hp1 : p⁻¹ = d * e⁻¹ := by rw [← hpe, mul_inv, inv_inv, mul_comm]
      generalize Heads.realEllipticE _ _ = z
      simp only [mul_inv, hp1]
      ring
    · rw [e1, Real.sqrt_mul (neg_pos.2 ha).le, Real.sqrt_mul hr.le,
        he, show d + d * p * t ^ 2 = d * (1 + p * t ^ 2) by ring]
      have r2 := Real.sq_sqrt hr.le
      have s2 := Real.sq_sqrt (hn t).le
      have q2 := Real.sq_sqrt hp.le
      have w2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      generalize √(-1 + p * t ^ 2) = R at *
      generalize √(1 + p * t ^ 2) = S at *
      generalize √p = Q at *
      generalize √2 = W at *
      generalize √(-a) = A at *
      rw [← s2]
      field_simp [d0, hp.ne', hq.ne', hA.ne', r0, s0, t0, w0]
      rw [w2, q2]
      rw [r2, s2]
      ring_nf
      rw [show S ^ 4 = (S ^ 2) ^ 2 by ring, s2]
      ring

private def exteriorQuarticRatioSample (s : String) : ℝ := if s = "a" then -1 else 1

private theorem exterior_quartic_ratio_sample_near : ∀ᶠ v : ℝ in 𝓝 (2 : ℝ), 0 < -1 + v ^ 4 := by
  have hc : Continuous (fun v : ℝ => -1 + v ^ 4) := by fun_prop
  exact hc.continuousAt.eventually (lt_mem_nhds (by norm_num))

theorem rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormRealForm_applies_real :
    ∃ env, RuleAppliesAt FieldInterpretation.real rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormRealForm env 2 := by
  refine ⟨exteriorQuarticRatioSample, ?_, ?_⟩
  · norm_num [rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormRealForm, rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, exteriorQuarticRatioSample,
      Condition.Holds, Defined, eval, FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real]
  · filter_upwards [exterior_quartic_ratio_sample_near] with x hx
    have h : 0 < 1 + x ^ 2 := by positivity
    norm_num [rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormRealForm, rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, exteriorQuarticRatioSample,
      Defined, eval, FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real,
      show intValue? (4 : ℝ) = some 4 from (intValue?_eq_some_iff _ _).mpr (by norm_num),
      hx.le, (Real.sqrt_pos.2 hx).ne', h.ne']

/-- At `a = -1`, `c = d = e = 1`, `x = 2`, the printed arcsine argument has square `8/3`. -/
theorem rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm_not_holds_real :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.heads rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have K := PowerDerivativeLaws.realWithHeads E
  have hc : ∀ c ∈ rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
        (PowerExtension.realWithHeads E) exteriorQuarticRatioSample c := by
    norm_num [rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, exteriorQuarticRatioSample, ConditionHoldsWithPowers,
      DefinedWithPowers, evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      K.pow_two, K.pow_neg_one, intValue?_two_real, intValue?_neg_one_real]
  have hF : ∀ᶠ v in 𝓝 (2 : ℝ), DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update exteriorQuarticRatioSample "x" v) rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.body := by
    filter_upwards [exterior_quartic_ratio_sample_near] with x hx
    have h : 0 < 1 + x ^ 2 := by positivity
    norm_num [rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, exteriorQuarticRatioSample, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, K.pow_two, K.pow_neg_one,
      pow_four_real, pow_four_defined_iff_true, intValue?_two_real, intValue?_neg_one_real,
      hx.le, (Real.sqrt_pos.2 hx).ne', h.ne']
  have bad := (h.2 E hE exteriorQuarticRatioSample hc 2 hF).1.self_of_nhds
  norm_num [rubi01_02_02_01Rule017XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, exteriorQuarticRatioSample, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    K.pow_two, K.pow_neg_one, pow_four_real, pow_four_defined_iff_true, intValue?_two_real, intValue?_neg_one_real] at bad
  have h3 := Real.sqrt_pos.2 (show (0 : ℝ) < 3 by norm_num)
  have hl : √2 * 2 ≤ √3 := by
    exact ((div_le_iff₀ h3).mp (by simpa only [div_eq_mul_inv] using bad.1.2)).trans_eq (one_mul _)
  have ht := pow_le_pow_left₀ (show (0 : ℝ) ≤ √2 * 2 by positivity) hl 2
  rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at ht
  norm_num at ht

end OSR.Rubi
