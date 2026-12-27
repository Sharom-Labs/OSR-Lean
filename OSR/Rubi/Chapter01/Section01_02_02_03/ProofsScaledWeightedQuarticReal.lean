module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules034To106
public import OSR.Toolkit.RuleApplicability
import OSR.FractionalPower.WithExt
import OSR.Toolkit.Elliptic
import OSR.Toolkit.EllipticExteriorArcsine
import OSR.Toolkit.EllipticFoldedWeightedQuartic
import OSR.Toolkit.EllipticReal

@[expose] public section
noncomputable section

/-! Real elliptic forms for the scaled quadratic weight. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def exteriorArcsineWeightedQuarticResult : Expr :=
  let a := Expr.var "a"
  let b := Expr.var "b"
  let c := Expr.var "c"
  let x := Expr.var "x"
  let root := fun u => Expr.app2 .root u (.int 2)
  let inv := fun u => Expr.pow u (.int (-1))
  let D := root (.app2 .sub (.pow b (.int 2)) (.app2 .mul (.app2 .mul (.int 4) a) c))
  let k := Expr.app2 .mul (inv a) (inv (.int 2))
  let p := Expr.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add b D)) k
  let r := Expr.app2 .mul (.app2 .mul (.int (-1)) (.app2 .sub b D)) k
  let g := Expr.app2 .sub p r
  let w := Expr.app2 .mul (root (.app2 .sub (.app2 .mul p (.pow x (.int 2))) (.int 1)))
    (inv (.app2 .mul (root g) x))
  let m := Expr.app2 .mul g (inv p)
  let C := root (.app2 .mul (.int (-1)) a)
  let φ := Expr.app1 .arcsin w
  let F := Expr.head ⟨"rubi1", "EllipticF"⟩ (.args [φ, m])
  let E := Expr.head ⟨"rubi1", "EllipticE"⟩ (.args [φ, m])
  let A := Expr.app2 .add (.app2 .add a (.app2 .mul b (.pow x (.int 2)))) (.app2 .mul c (.pow x (.int 4)))
  .app2 .add (.app2 .mul (.var "d") (.app2 .mul (inv (.app2 .mul (root p) C)) F))
    (.app2 .mul (.app2 .mul (.var "e") (inv c)) (.app2 .add (.app2 .mul (root A) (inv x))
      (.app2 .mul a (.app2 .mul (.app2 .mul (root p) (inv C)) E))))

/-- For negative `a`, the signed exterior arcsine stays real on the whole integrand domain. -/
def rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNegativeRealForm : CalculusRule :=
  { rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedForm with
    id := rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.id ++ "NegativeRealForm"
    result := exteriorArcsineWeightedQuarticResult
    conditions := rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.conditions ++ [.gt (.int 0) (.var "a")] }

def rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNegativeRealForm.heads : List HeadSemantics :=
  [Heads.ellipticF, Heads.ellipticE]

theorem rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNegativeRealForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNegativeRealForm.heads
      rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNegativeRealForm .real := by
  refine ⟨?_, fun E hE env hcs t hF => ?_⟩
  · simp [rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNegativeRealForm.heads,
      AllHeadsHaveMeaning, Heads.ellipticF, Heads.ellipticE]
  have K := PowerDerivativeLaws.realWithHeads E
  have hF' : E.Admits HeadSemantics.real [Heads.ellipticF] := fun s h => hE s (by
    simp only [List.mem_singleton] at h; subst s; simp [rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNegativeRealForm.heads])
  have hE' : E.Admits HeadSemantics.real [Heads.ellipticE] := fun s h => hE s (by
    simp only [List.mem_singleton] at h; subst s; simp [rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNegativeRealForm.heads])
  have hf := EllipticFHeadHasItsMeaning.real hF'
  have he := EllipticEHeadHasItsMeaning.real hE'
  have hve : ∀ φ m, E.head ⟨"rubi1", "EllipticE"⟩ [φ, m] = Heads.realEllipticE φ m := he.val
  have hde : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticE"⟩ [φ, m] ↔ Heads.RealEllipticEDomain φ m := he.dom
  have hv : ∀ φ m, E.head ⟨"rubi1", "EllipticF"⟩ [φ, m] = Heads.realEllipticF φ m := hf.val
  have hd : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticF"⟩ [φ, m] ↔ Heads.RealEllipticDomain φ m := hf.dom
  simp [rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNegativeRealForm,
    rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, exteriorArcsineWeightedQuarticResult,
    ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, hv, hd, hve, hde, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real, pow_four_real,
    pow_four_defined_iff_true] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨hΔ, d0, e0, a0, b0, c0, ⟨-, hb⟩, hw, ha⟩ := hcs
  have hΔ' := sub_pos.mpr hΔ
  have hD := Real.sqrt_pos.2 hΔ'
  have hDsq := Real.sq_sqrt hΔ'.le
  simp only [← sub_eq_add_neg] at hb
  generalize √(b ^ 2 - 4 * a * c) = D at *
  obtain ⟨hp, hrp, hfac⟩ := exterior_arcsine_quartic_parameters ha hD hDsq hb
  generalize hp' : -(b + D) * (a⁻¹ * 2⁻¹) = p at *
  generalize hr' : -(b - D) * (a⁻¹ * 2⁻¹) = r at *
  have hC := neg_pos.2 ha
  have near : ∀ᶠ v in 𝓝 t, 1 < p * v ^ 2 ∧ 0 < 1 - r * v ^ 2 := hF.2.mono fun v hv =>
    exterior_arcsine_quartic_factors hrp (pos_of_mul_pos_right
      ((hfac v) ▸ pos_of_sqrt_ne (ne_zero_of_or_pow_neg_one_defined_real hv id)) hC.le)
  have bounds := near.mono fun v (h : 1 < p * v ^ 2 ∧ 0 < 1 - r * v ^ 2) =>
    let d := hasDerivAt_elliptic_exterior_arcsine hC hp hrp h.1 h.2
    And.intro d.1 d.2.1
  have hp'' : (-D + -b) * (a⁻¹ * 2⁻¹) = p := by rw [← hp']; ring
  have hr'' : (D - b) * (a⁻¹ * 2⁻¹) = r := by rw [← hr']; ring
  have hpi : 2 * a * (-D + -b)⁻¹ = p⁻¹ := by
    rw [← hp'', mul_inv, mul_inv, inv_inv, inv_inv]; ring
  have hbd : -D + -b ≠ 0 := fun h => hp.ne' (by rw [← hp'', h, zero_mul])
  have hg := sub_pos.2 hrp
  have h0 : ∀ᶠ v : ℝ in 𝓝 t, v ≠ 0 := near.mono fun _ hv h => by rw [h] at hv; norm_num at hv
  simp only [hp'', hr'', hpi]
  refine ⟨?_, ?_⟩
  · have rd : 4 * a * c ≤ b ^ 2 ∧ (¬a = 0 ∨ (PowerExtension.realWithHeads E).powDefined a (-1)) :=
      ⟨hΔ.le, Or.inl a0⟩
    have bd : ∀ᶠ v : ℝ in 𝓝 t,
        let w := √(p * v ^ 2 - 1) * (v⁻¹ * (√(p - r))⁻¹)
        (-1 ≤ w ∧ w ≤ 1) ∧ Heads.RealEllipticDomain (Real.arcsin w) ((p - r) * p⁻¹) := bounds.mono fun _ h => by
      simpa only [div_eq_mul_inv, mul_inv, mul_comm (√(p - r))⁻¹] using h
    have amp := And.intro
      (And.intro (And.intro rd (near.mono fun _ h => h.1.le))
        (And.intro (And.intro rd hrp.le) (h0.mono fun v h =>
          (Or.inl (show √(p - r) ≠ 0 ∧ v ≠ 0 from ⟨(Real.sqrt_pos.2 hg).ne', h⟩) : √(p - r) ≠ 0 ∧ v ≠ 0 ∨ (PowerExtension.realWithHeads E).powDefined (√(p - r) * v) (-1)))))
      (And.intro (bd.mono fun _ h => h.1.1) (bd.mono fun _ h => h.1.2))
    have pm : ¬-D + -b = 0 ∧ ¬a = 0 ∨ (PowerExtension.realWithHeads E).powDefined p (-1) :=
      Or.inl ⟨hbd, a0⟩
    have hdom := bd.mono fun _ h => h.2
    refine ⟨⟨⟨⟨⟨rd, hp.le⟩, ha.le⟩, Or.inl ⟨(Real.sqrt_pos.2 hp).ne', (Real.sqrt_pos.2 hC).ne'⟩⟩,
      ⟨⟨amp, ⟨rd, pm⟩⟩, hdom⟩⟩, Or.inl c0, ⟨hF.1, h0.mono fun _ h => Or.inl h⟩,
      ⟨⟨rd, hp.le⟩, ha.le, Or.inl (Real.sqrt_pos.2 hC).ne'⟩,
      ⟨amp, ⟨rd, pm⟩⟩, hdom.mono fun _ h => Or.inr h⟩
  · have ht := near.self_of_nhds
    simpa only [div_eq_mul_inv, mul_inv, mul_comm (√p)⁻¹, mul_comm (√(p - r))⁻¹] using
      hasDerivAt_elliptic_exterior_arcsine_weighted (d := d) (e := e) ha c0 hp hrp ht.1 ht.2 (hfac t)

def foldedArctanScaledWeightedQuarticResult : Expr :=
  let a := Expr.var "a"
  let b := Expr.var "b"
  let c := Expr.var "c"
  let x := Expr.var "x"
  let q := Expr.pow (.app2 .mul c (.pow a (.int (-1)))) (.pow (.int 4) (.int (-1)))
  let y := Expr.app2 .mul q x
  let φ := Expr.app1 .arctan (.app2 .mul (.app2 .mul (.int 2) y)
    (.pow (.app2 .sub (.int 1) (.pow y (.int 2))) (.int (-1))))
  let m := Expr.app2 .add (.pow (.int 2) (.int (-1))) (.app2 .mul
    (.app2 .mul (.app2 .mul (.int (-1)) b) (.pow q (.int 2)))
    (.pow (.app2 .mul (.int 4) c) (.int (-1))))
  let U := Expr.app2 .add (.int 1) (.pow y (.int 2))
  let A := Expr.app2 .add (.app2 .add a (.app2 .mul b (.pow x (.int 2)))) (.app2 .mul c (.pow x (.int 4)))
  let k := Expr.pow (.app2 .mul q (.app2 .root a (.int 2))) (.int (-1))
  let P := Expr.app2 .mul (.app2 .mul x (.app2 .root A (.int 2)))
    (.pow (.app2 .mul a U) (.int (-1)))
  let W := Expr.app2 .sub (.app2 .mul k (.head ⟨"rubi1", "EllipticE"⟩ (.args [φ, m]))) P
  let F := Expr.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int 2) q) (.app2 .root a (.int 2))) (.int (-1)))
    (.head ⟨"rubi1", "EllipticF"⟩ (.args [φ, m]))
  let eQ := Expr.app2 .mul (.var "e") (.pow (.pow q (.int 2)) (.int (-1)))
  .app2 .sub (.app2 .mul (.app2 .add (.var "d") eQ) F) (.app2 .mul eQ W)

/-- Folding the amplitude into the principal arctangent keeps the formula real wherever the
positive-leading quartic is positive, including both exterior components. -/
def rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedFormPositiveRealForm : CalculusRule :=
  { rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedForm with
    id := rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.id ++ "PositiveRealForm"
    result := foldedArctanScaledWeightedQuarticResult
    conditions := rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.conditions ++ [.gt (.var "a") (.int 0)] }

def rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedFormPositiveRealForm.heads : List HeadSemantics :=
  [Heads.ellipticF, Heads.ellipticE]

theorem rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedFormPositiveRealForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedFormPositiveRealForm.heads
      rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedFormPositiveRealForm .real := by
  refine ⟨?_, fun E hE env hcs t hF => ?_⟩
  · simp [rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedFormPositiveRealForm.heads,
      AllHeadsHaveMeaning, Heads.ellipticF, Heads.ellipticE]
  have K := PowerDerivativeLaws.realWithHeads E
  have hF' : E.Admits HeadSemantics.real [Heads.ellipticF] := fun s h => hE s (by
    simp only [List.mem_singleton] at h; subst s; simp [rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedFormPositiveRealForm.heads])
  have hE' : E.Admits HeadSemantics.real [Heads.ellipticE] := fun s h => hE s (by
    simp only [List.mem_singleton] at h; subst s; simp [rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedFormPositiveRealForm.heads])
  have hf := EllipticFHeadHasItsMeaning.real hF'
  have he := EllipticEHeadHasItsMeaning.real hE'
  have hve : ∀ φ m, E.head ⟨"rubi1", "EllipticE"⟩ [φ, m] = Heads.realEllipticE φ m := he.val
  have hde : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticE"⟩ [φ, m] ↔ Heads.RealEllipticEDomain φ m := he.dom
  have hv : ∀ φ m, E.head ⟨"rubi1", "EllipticF"⟩ [φ, m] = Heads.realEllipticF φ m := hf.val
  have hd : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticF"⟩ [φ, m] ↔ Heads.RealEllipticDomain φ m := hf.dom
  simp [rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedFormPositiveRealForm,
    rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, foldedArctanScaledWeightedQuarticResult,
    ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, hv, hd, hve, hde, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real, pow_four_real,
    pow_four_defined_iff_true] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨hΔ, d0, e0, a0, b0, c0, ⟨-, hb⟩, hw, ha⟩ := hcs
  have hD : 0 < b ^ 2 - 4 * a * c := sub_pos.mpr hΔ
  rw [← sub_eq_add_neg] at hb
  have hB := (mul_neg_of_neg_of_pos hb ha)
  rw [inv_mul_cancel_right₀ a0] at hB
  have hneg : b < 0 := by linarith [Real.sqrt_nonneg (b ^ 2 - 4 * a * c)]
  have hcmp : √(b ^ 2 - 4 * a * c) < -b := by linarith
  have hcpos : 0 < c := by
    have hsq := pow_lt_pow_left₀ hcmp (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
    rw [Real.sq_sqrt hD.le] at hsq
    have hac : 0 < a * c := by nlinarith
    exact pos_of_mul_pos_right hac ha.le
  have hca := mul_pos hcpos (inv_pos.2 ha)
  have near : ∀ᶠ v in 𝓝 t, 0 < a + b * v ^ 2 + c * v ^ 4 :=
    hF.2.mono fun v hv => pos_of_sqrt_ne (ne_zero_of_or_pow_neg_one_defined_real hv id)
  obtain ⟨hqd, q, hq, hq4, hqe⟩ := exists_pow_one_fourth_eq_real (E := E) hca
  simp only [hqe] at *
  have hc : c = a * q ^ 4 := by rw [hq4]; field_simp
  obtain ⟨hm, hfac⟩ := positive_quartic_folded_parameters ha hneg hq hc (by linarith : 0 < b ^ 2 - 4 * a * c)
  have bounds := near.mono fun v hp =>
    let d := hasDerivAt_elliptic_folded_arctan_quartic ha hq hm hp (hfac v)
    And.intro d.1 d.2.1
  refine ⟨?_, ?_⟩
  · have qd : (¬a = 0 ∨ (PowerExtension.realWithHeads E).powDefined a (-1)) ∧
          ((∃ n, intValue? (4 : ℝ)⁻¹ = some n ∧ (n < 0 → ¬c = 0 ∧ ¬a = 0)) ∨
            (PowerExtension.realWithHeads E).powDefined (c * a⁻¹) 4⁻¹) := ⟨Or.inl a0, Or.inr hqd⟩
    have q2d : ¬q = 0 ∨ (PowerExtension.realWithHeads E).powDefined (q ^ 2) (-1) := Or.inl hq.ne'
    have qs := Real.sqrt_pos.2 ha
    have phid := And.intro qd (bounds.mono fun v h =>
      (Or.inl h.1 : _ ∨ (PowerExtension.realWithHeads E).powDefined (1 - (q * v) ^ 2) (-1)))
    have md : ¬c = 0 ∨ (PowerExtension.realWithHeads E).powDefined (4 * c) (-1) := Or.inl c0
    refine ⟨⟨⟨qd, q2d⟩, ⟨⟨qd, ha.le⟩, Or.inl ⟨hq.ne', qs.ne'⟩⟩, ⟨phid, qd, md⟩, ?_⟩,
      ⟨qd, q2d⟩, ⟨⟨⟨qd, ha.le⟩, Or.inl ⟨hq.ne', qs.ne'⟩⟩, ⟨phid, qd, md⟩, ?_⟩,
      hF.1, qd, Eventually.of_forall fun v => Or.inl ⟨a0, by positivity⟩⟩
    · exact bounds.mono fun _ h => by simpa only [div_eq_mul_inv] using h.2
    · exact bounds.mono fun _ h => Or.inr (by simpa only [div_eq_mul_inv] using h.2)
  · have hA := near.self_of_nhds
    have dd := (hasDerivAt_elliptic_folded_arctan_quartic ha hq hm hA (hfac t)).2.2.1
    have dF := dd.const_mul (2 * q * √a)⁻¹
    have dW := hasDerivAt_elliptic_folded_arctan_weighted_quartic (d := 1) ha hq hm hc hA (hfac t)
    have dS := (dF.const_mul (d + e * (q ^ 2)⁻¹)).sub (dW.const_mul (e * (q ^ 2)⁻¹))
    simp only [Pi.sub_apply, div_eq_mul_inv, mul_inv, one_mul, mul_comm q⁻¹, mul_comm a⁻¹] at dS
    refine (dS.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)).congr_deriv ?_
    · simp only [Pi.sub_apply]
      rw [show 2⁻¹ * q⁻¹ * (√a)⁻¹ = (√a)⁻¹ * (q⁻¹ * 2⁻¹) by ring]
    · field_simp [hq.ne', (Real.sqrt_pos.2 ha).ne', (Real.sqrt_pos.2 hA).ne']
      ring

private theorem scaled_weighted_sample_sqrt : √(9 : ℝ) = 3 :=
  (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)

private def scaledWeightedPositiveSample (s : String) : ℝ := if s = "b" then -5 else if s = "c" ∨ s = "e" then 4 else if s = "d" then -1 else 1

private theorem scaled_weighted_positive_sample_near : ∀ᶠ v : ℝ in 𝓝 (0 : ℝ), 0 < 1 + -(5 * v ^ 2) + 4 * v ^ 4 := by
  have hc : Continuous (fun v : ℝ => 1 + -(5 * v ^ 2) + 4 * v ^ 4) := by fun_prop
  exact hc.continuousAt.eventually (lt_mem_nhds (by norm_num))

theorem rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedFormPositiveRealForm_applies_real :
    ∃ env, RuleAppliesAt FieldInterpretation.real rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedFormPositiveRealForm env 0 := by
  refine ⟨scaledWeightedPositiveSample, ?_, ?_⟩
  · norm_num [rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedFormPositiveRealForm, rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, scaledWeightedPositiveSample, Condition.Holds, Defined, eval,
      FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real, scaled_weighted_sample_sqrt]
  · filter_upwards [scaled_weighted_positive_sample_near] with v hv
    norm_num [rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedFormPositiveRealForm, rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, scaledWeightedPositiveSample, Defined, eval, FieldInterpretation.real,
      intValue?_two_real, intValue?_neg_one_real,
      show intValue? (4 : ℝ) = some 4 from (intValue?_eq_some_iff _ _).mpr (by norm_num),
      hv.le, (Real.sqrt_pos.2 hv).ne']

private def scaledWeightedNegativeSample (s : String) : ℝ := if s = "a" then -2 else if s = "d" then 2 else 1

private theorem scaled_weighted_negative_sample_near : ∀ᶠ v : ℝ in 𝓝 (2 : ℝ), 0 < -2 + v ^ 2 + v ^ 4 := by
  have hc : Continuous (fun v : ℝ => -2 + v ^ 2 + v ^ 4) := by fun_prop
  exact hc.continuousAt.eventually (lt_mem_nhds (by norm_num))

theorem rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNegativeRealForm_applies_real :
    ∃ env, RuleAppliesAt FieldInterpretation.real rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNegativeRealForm env 2 := by
  refine ⟨scaledWeightedNegativeSample, ?_, ?_⟩
  · norm_num [rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNegativeRealForm, rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, scaledWeightedNegativeSample, Condition.Holds, Defined, eval,
      FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real, scaled_weighted_sample_sqrt]
  · filter_upwards [scaled_weighted_negative_sample_near] with v hv
    norm_num [rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNegativeRealForm, rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, scaledWeightedNegativeSample, Defined, eval, FieldInterpretation.real,
      intValue?_two_real, intValue?_neg_one_real,
      show intValue? (4 : ℝ) = some 4 from (intValue?_eq_some_iff _ _).mpr (by norm_num),
      hv.le, (Real.sqrt_pos.2 hv).ne']

/-- With `a = -2`, `b = c = e = 1`, `d = 2`, `x = 2`, the quartic is 18 but a printed root is not real. -/
theorem rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedForm_not_holds_real :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.heads rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedForm .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have K := PowerDerivativeLaws.realWithHeads E
  have hc : ∀ c ∈ rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) scaledWeightedNegativeSample c := by
    norm_num [rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, scaledWeightedNegativeSample, ConditionHoldsWithPowers, DefinedWithPowers,
      evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, K.pow_two, K.pow_neg_one,
      intValue?_two_real, intValue?_neg_one_real, scaled_weighted_sample_sqrt]
  have hF : ∀ᶠ v in 𝓝 (2 : ℝ), DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update scaledWeightedNegativeSample "x" v) rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.body := by
    filter_upwards [scaled_weighted_negative_sample_near] with v hv
    norm_num [rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, scaledWeightedNegativeSample, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, K.pow_two, intValue?_two_real,
      intValue?_neg_one_real, pow_four_real, pow_four_defined_iff_true, hv.le, (Real.sqrt_pos.2 hv).ne']
  have bad := (h.2 E hE scaledWeightedNegativeSample hc 2 hF).1.self_of_nhds
  norm_num [rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, scaledWeightedNegativeSample, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    K.pow_two, K.pow_neg_one, intValue?_two_real, intValue?_neg_one_real, pow_four_real, pow_four_defined_iff_true,
    scaled_weighted_sample_sqrt] at bad

end OSR.Rubi
