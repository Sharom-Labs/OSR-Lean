module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_03.StatedRules046To052
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import OSR.FractionalPower.WithExt
import OSR.Toolkit.Elliptic
import OSR.Toolkit.FractionalRoots
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.RealPowers
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Real quadratic elliptic antiderivatives on the two disconnected intervals

For `a < 0` and `b > 0`, `a + b x²` has a real square root away from zero on two
intervals. Using `acos(q |x|)` instead of `acos(q x)` keeps the integration path
within the principal half-quadrant. The factor `x/|x|` restores the orientation.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem abs_arccos_domain {a b c d x : ℝ} (hc : 0 < c) (hd : d < 0)
    (hA : 0 < a - b * c / d) (hR : 0 < c + d * x ^ 2) (hS : 0 < a + b * x ^ 2) :
    let q := √(-d / c)
    let m := b * c / (b * c - a * d)
    let z := q * |x|
    Heads.RealEllipticDomain (Real.arccos z) m ∧
      0 < 1 - z ^ 2 ∧ z ∈ Set.Ioo (-1 : ℝ) 1 ∧
      √(c + d * x ^ 2) = √c * √(1 - z ^ 2) ∧
      √(a + b * x ^ 2) = √(a - b * c / d) * √(1 - m * Real.sin (Real.arccos z) ^ 2) := by
  dsimp only
  set z := √(-d / c) * |x| with hz
  have hq2 : (√(-d / c)) ^ 2 = -d / c := Real.sq_sqrt (div_nonneg (neg_nonneg.2 hd.le) hc.le)
  have hz2 : z ^ 2 = -d / c * x ^ 2 := by rw [hz, mul_pow, hq2, sq_abs]
  have hz0 : 0 ≤ z := by positivity
  have eR : c + d * x ^ 2 = c * (1 - z ^ 2) := by rw [hz2]; field_simp [hd.ne, hc.ne']; ring
  have hzS : 0 < 1 - z ^ 2 := (pos_of_mul_pos_right (eR ▸ hR) hc.le)
  have hzlt : z ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, by nlinarith⟩
  have hsin : Real.sin (Real.arccos z) ^ 2 = 1 - z ^ 2 := by
    rw [Real.sin_arccos, Real.sq_sqrt hzS.le]
  have hm0 : b * c - a * d ≠ 0 := by
    intro he
    have he' : (a - b * c / d) * d = -(b * c - a * d) := by field_simp [hd.ne, hc.ne']; ring
    rw [he, neg_zero] at he'
    exact (mul_ne_zero hA.ne' hd.ne) he'
  have eS : a + b * x ^ 2 = (a - b * c / d) * (1 - b * c / (b * c - a * d) * Real.sin (Real.arccos z) ^ 2) := by
    rw [hsin, hz2]; field_simp [hd.ne, hc.ne', hm0]; ring
  have hp := pos_of_mul_pos_right (eS ▸ hS) hA.le
  refine ⟨Heads.realEllipticDomain_of_abs_le ?_ ?_ hp, hzS, hzlt, ?_, ?_⟩
  · linarith [Real.arccos_nonneg z, Real.pi_pos]
  · exact Real.arccos_le_pi_div_two.2 hz0
  · rw [eR, Real.sqrt_mul hc.le]
  · rw [eS, Real.sqrt_mul hA.le]

private theorem signed_arccos_comp_deriv {q x m K g' : ℝ} {g : ℝ → ℝ → ℝ} (hx : x ≠ 0)
    (hz : q * |x| ∈ Set.Ioo (-1 : ℝ) 1)
    (h : HasDerivAt (fun z => g z m) g' (Real.arccos (q * |x|))) :
    HasDerivAt (fun v : ℝ => v * |v|⁻¹ * (K * g (Real.arccos (q * |v|)) m))
      (-(K * g' * q * (√(1 - (q * |x|) ^ 2))⁻¹)) x := by
  let s := |x| / x
  have habs := eventually_abs_eq_sign_mul hx
  have h1 : HasDerivAt (fun v : ℝ => |v|) s x :=
    by simpa using ((hasDerivAt_id' x).const_mul s).congr_of_eventuallyEq (habs.mono fun _ hv => hv.2)
  have h2 := (Real.hasDerivAt_arccos (ne_of_gt hz.1) (ne_of_lt hz.2)).comp x (h1.const_mul q)
  have hs : s * s = 1 := by dsimp only [s]; rw [← sq, div_pow, sq_abs, div_self (pow_ne_zero 2 hx)]
  have hd := ((h.comp x h2).const_mul K).const_mul s
  refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
  · refine habs.mono fun v hv => ?_
    have he : v * |v|⁻¹ = s := by
      apply (mul_inv_eq_iff_eq_mul₀ (abs_ne_zero.2 hv.1)).2
      rw [hv.2, ← mul_assoc, hs, one_mul]
    simp [Function.comp_def, he]
  · calc
      _ = (s * s) * (-(K * g' * q * (√(1 - (q * |x|) ^ 2))⁻¹)) := by ring
      _ = _ := by rw [hs, one_mul]

/-- The signed principal-amplitude form for the two quadratic elliptic rules. -/
def signedQuadraticEllipticResult (reciprocal : Bool) : Expr :=
  let a : Expr := .var "a"
  let b : Expr := .var "b"
  let c : Expr := .var "c"
  let d : Expr := .var "d"
  let x : Expr := .var "x"
  let neg (u : Expr) := .app2 .mul (.int (-1)) u
  let sqrt (u : Expr) := .app2 .root u (.int 2)
  let inv (u : Expr) := .pow u (.int (-1))
  let mul := Expr.app2 .mul
  let add := Expr.app2 .add
  let q := sqrt (mul (neg d) (inv c))
  let A := sqrt (add a (neg (mul (mul b c) (inv d))))
  let m := mul (mul b c) (inv (add (mul b c) (neg (mul a d))))
  let den := mul (sqrt c) q
  let weight := if reciprocal then neg (inv (mul den A)) else neg (mul A (inv den))
  mul (mul x (inv (.app1 .abs x)))
    (mul weight (.head ⟨"rubi1", if reciprocal then "EllipticF" else "EllipticE"⟩
      (.args [.app1 .arccos (mul q (.app1 .abs x)), m])))

private theorem radicand_pos_of_negative_constant (E : HeadInterpretation ℝ) {a b t : ℝ}
    (ha : a < 0) (h : ∀ᶠ x in 𝓝 t, 0 ≤ a + b * x ^ 2) : 0 < a + b * t ^ 2 := by
  have h' := h.self_of_nhds
  have hb : 0 < b := by
    by_contra! hb
    linarith [mul_nonpos_of_nonpos_of_nonneg hb (sq_nonneg t)]
  have ht : t ≠ 0 := by rintro rfl; simp at h'; linarith
  have hd : ∀ᶠ x in 𝓝 t, (FieldInterpretation.real.withHeadInterpretation E).rootDefined (a + b * x ^ 2) 2 :=
    h.mono fun _ hx => (root_two_defined_iff_nonneg_withHeadInterpretation _ _).2 hx
  exact lt_of_le_of_ne h' (Ne.symm ((InterpretationLawsNearPoint.realWithHeads E).radicand _ _ t
    (((hasStrictDerivAt_pow 2 t).const_mul b).const_add a) hd fun _ hzero => by
      norm_num at hzero
      exact (mul_ne_zero hb.ne' (mul_ne_zero two_ne_zero ht)) (by simpa [mul_assoc] using hzero)))

private theorem elliptic_coefficient_facts {a b c d : ℝ} (hc : 0 < c) (hdc : d * c⁻¹ < 0)
    (ha : 0 < a + -(b * c * d⁻¹)) :
    d < 0 ∧ 0 < -d * c⁻¹ ∧ 0 < a - b * c / d ∧ b * c + -(a * d) ≠ 0 := by
  have hd : d < 0 := neg_of_mul_neg_left hdc (inv_nonneg.2 hc.le)
  refine ⟨hd, mul_pos (neg_pos.2 hd) (inv_pos.2 hc), by simpa only [sub_eq_add_neg, div_eq_mul_inv] using ha, ?_⟩
  intro hm
  apply ha.ne'
  apply (mul_left_inj' hd.ne).1
  field_simp [hd.ne]
  linear_combination -hm

private theorem real_inverse_domain (E : HeadInterpretation ℝ) (u : ℝ) :
    ((∃ j : ℤ, (FieldInterpretation.real.withHeadInterpretation E).toInt? (-1) = some j ∧ (j < 0 → u ≠ 0)) ∨
      (0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = k)) ↔ u ≠ 0 := by
  change ((∃ j : ℤ, intValue? (-1 : ℝ) = some j ∧ (j < 0 → u ≠ 0)) ∨
      RealPowerIsDefined u (-1)) ↔ u ≠ 0
  constructor
  · rintro (⟨j, hj, h⟩ | h)
    · rw [intValue_real_neg_one, Option.some.injEq] at hj
      subst j
      exact h (by decide)
    · exact h.ne_zero
  · intro h
    exact .inl ⟨-1, intValue_real_neg_one, fun _ => h⟩

private theorem real_square_domain (E : HeadInterpretation ℝ) (u : ℝ) :
    ((∃ j : ℤ, (FieldInterpretation.real.withHeadInterpretation E).toInt? 2 = some j ∧ (j < 0 → u ≠ 0)) ∨
      (0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, (2 : ℝ) = k)) ↔ True :=
  iff_true_intro (.inl ⟨2, intValue_real_two, fun h => by omega⟩)

private theorem real_arccos_values (E : HeadInterpretation ℝ) (u : ℝ) :
    (FieldInterpretation.real.withHeadInterpretation E).fn .arccos u = Real.arccos u ∧
    ((FieldInterpretation.real.withHeadInterpretation E).fnDefined .arccos u ↔ u ∈ Set.Icc (-1 : ℝ) 1) :=
  ⟨rfl, Iff.rfl⟩

/-- RUBI 1.1.3.3 #42, real signed amplitude when the first constant is nonpositive. -/
def rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormSignedAmplitude : CalculusRule :=
  { rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormNondegenerate with
    id := "integration.rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormSignedAmplitude"
    conditions := rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormNondegenerate.conditions.take 3 ++ [.ge (.int 0) (.var "a")]
    result := signedQuadraticEllipticResult true
    description := "RUBI 1.1.3.3 #42, real signed amplitude" }

noncomputable def rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormSignedAmplitude.heads : List HeadSemantics := [Heads.ellipticF]

set_option linter.unusedSimpArgs false in
theorem rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormSignedAmplitude_holds_real :
    rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormSignedAmplitude.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormSignedAmplitude.heads .real := by
  refine ⟨ellipticF_allHeadsHaveMeaning_real, fun E hE env hc t hF => ?_⟩
  have H := EllipticFHeadHasItsMeaning.real hE
  let L := PowerDerivativeLaws.realWithHeads E
  simp only [rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormSignedAmplitude, rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormNondegenerate, signedQuadraticEllipticResult,
    List.take, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc hF ⊢
  read_real at hc hF ⊢
  simp only [L.pow_neg_one, L.pow_two, H.val, H.dom, real_inverse_domain, real_square_domain,
    real_arccos_values, realWithHeads_lt, Real.rpow_neg_one, Real.rpow_two, neg_one_mul, true_and, one_mul] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨⟨-, hdc⟩, hc, ⟨-, hA⟩, ha⟩ := hc
  have hA : 0 < a + -(b * c * d⁻¹) := by simpa only [neg_mul] using hA
  have hA' : 0 < a - b * c / d := by simpa only [sub_eq_add_neg, div_eq_mul_inv] using hA
  obtain ⟨hd, hq, -, hm⟩ := elliptic_coefficient_facts hc hdc hA
  have hden := mul_ne_zero (Real.sqrt_pos.2 hc).ne' (Real.sqrt_pos.2 hq).ne'
  have hA0 := (Real.sqrt_pos.2 hA).ne'
  have han : a ≤ 0 := ha.elim le_of_lt (fun h => h ▸ le_rfl)
  have hRS : ∀ᶠ v in 𝓝 t, 0 < c + d * v ^ 2 ∧ 0 < a + b * v ^ 2 :=
    hF.mono fun _ h => ⟨Real.sqrt_pos.1 (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm (right_ne_zero_of_mul h.2))),
      Real.sqrt_pos.1 (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm (left_ne_zero_of_mul h.2)))⟩
  have localFacts (v : ℝ) (hR : 0 < c + d * v ^ 2) (hS : 0 < a + b * v ^ 2) :=
    abs_arccos_domain hc hd hA' hR hS
  have nv (v : ℝ) (hS : 0 < a + b * v ^ 2) : v ≠ 0 := by rintro rfl; simp at hS; linarith
  refine ⟨hRS.mono fun v ⟨hR, hS⟩ => ?_, ?_⟩
  · obtain ⟨hdom, -, hz, -, -⟩ := localFacts v hR hS
    simp only [div_eq_mul_inv, sub_eq_add_neg] at hdom hz
    exact ⟨abs_ne_zero.2 (nv v hS), ⟨⟨⟨hc.le, hc.ne', hq.le⟩, hd.ne, hA.le⟩, mul_ne_zero hden hA0⟩,
      ⟨⟨⟨hc.ne', hq.le⟩, ⟨hz.1.le, hz.2.le⟩⟩, hm⟩, hdom⟩
  · obtain ⟨hR, hS⟩ := hRS.self_of_nhds
    obtain ⟨hdom, hzS, hz, hr, hs⟩ := localFacts t hR hS
    simp only [div_eq_mul_inv, sub_eq_add_neg] at hdom hz hzS hr hs
    have hD := signed_arccos_comp_deriv (K := -(√c * √(-d * c⁻¹) * √(a + -(b * c * d⁻¹)))⁻¹)
      (nv t hS) hz (Heads.hasDerivAt_realEllipticF hdom)
    refine hD.congr_deriv ?_
    rw [hr, hs]
    have hq0 := (Real.sqrt_pos.2 hq).ne'
    have hc0 := (Real.sqrt_pos.2 hc).ne'
    have hz0 := (Real.sqrt_pos.2 hzS).ne'
    have hk0 := (Real.sqrt_pos.2 hdom.pos).ne'
    simp only [sub_eq_add_neg] at hk0 ⊢
    generalize √(1 + -(√(-d * c⁻¹) * |t|) ^ 2) = R at *
    generalize √(1 + -(b * c * (b * c + -(a * d))⁻¹ * Real.sin (Real.arccos (√(-d * c⁻¹) * |t|)) ^ 2)) = S at *
    generalize √(-d * c⁻¹) = q at *
    generalize √(a + -(b * c * d⁻¹)) = A at *
    field_simp

/-- RUBI 1.1.3.3 #47, real signed amplitude when the first constant is negative. -/
def rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormSignedAmplitude : CalculusRule :=
  { rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate with
    id := "integration.rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormSignedAmplitude"
    conditions := rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate.conditions.take 3 ++ [.gt (.int 0) (.var "a")]
    result := signedQuadraticEllipticResult false
    description := "RUBI 1.1.3.3 #47, real signed amplitude" }

noncomputable def rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormSignedAmplitude.heads : List HeadSemantics := [Heads.ellipticE]

set_option linter.unusedSimpArgs false in
theorem rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormSignedAmplitude_holds_real :
    rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormSignedAmplitude.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormSignedAmplitude.heads .real := by
  refine ⟨ellipticE_allHeadsHaveMeaning_real, fun E hE env hc t hF => ?_⟩
  have H := EllipticEHeadHasItsMeaning.real hE
  let L := PowerDerivativeLaws.realWithHeads E
  simp only [rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormSignedAmplitude, rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate, signedQuadraticEllipticResult,
    List.take, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc hF ⊢
  read_real at hc hF ⊢
  simp only [L.pow_neg_one, L.pow_two, H.val, H.dom, real_inverse_domain, real_square_domain,
    real_arccos_values, realWithHeads_lt, Real.rpow_neg_one, Real.rpow_two, neg_one_mul, true_and, one_mul] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨⟨-, hdc⟩, hc, ⟨-, hA⟩, ha⟩ := hc
  have hA : 0 < a + -(b * c * d⁻¹) := by simpa only [neg_mul] using hA
  have hA' : 0 < a - b * c / d := by simpa only [sub_eq_add_neg, div_eq_mul_inv] using hA
  obtain ⟨hd, hq, -, hm⟩ := elliptic_coefficient_facts hc hdc hA
  have hden := mul_ne_zero (Real.sqrt_pos.2 hc).ne' (Real.sqrt_pos.2 hq).ne'
  have hA0 := (Real.sqrt_pos.2 hA).ne'
  have han : a ≤ 0 := ha.le
  have hs : 0 < a + b * t ^ 2 := radicand_pos_of_negative_constant E ha (hF.mono fun _ h => h.1)
  have hsN : ∀ᶠ v in 𝓝 t, 0 < a + b * v ^ 2 :=
    (show ContinuousAt (fun v : ℝ => a + b * v ^ 2) t by fun_prop).eventually (lt_mem_nhds hs)
  have hRS : ∀ᶠ v in 𝓝 t, 0 < c + d * v ^ 2 ∧ 0 < a + b * v ^ 2 :=
    (hF.and hsN).mono fun _ h => ⟨Real.sqrt_pos.1 (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h.1.2.2)), h.2⟩
  have localFacts (v : ℝ) (hR : 0 < c + d * v ^ 2) (hS : 0 < a + b * v ^ 2) :=
    abs_arccos_domain hc hd hA' hR hS
  have nv (v : ℝ) (hS : 0 < a + b * v ^ 2) : v ≠ 0 := by rintro rfl; simp at hS; linarith
  refine ⟨hRS.mono fun v ⟨hR, hS⟩ => ?_, ?_⟩
  · obtain ⟨hdom, -, hz, -, -⟩ := localFacts v hR hS
    simp only [div_eq_mul_inv, sub_eq_add_neg] at hdom hz
    exact ⟨abs_ne_zero.2 (nv v hS), ⟨⟨hd.ne, hA.le⟩, ⟨hc.le, hc.ne', hq.le⟩, hden⟩,
      ⟨⟨⟨hc.ne', hq.le⟩, ⟨hz.1.le, hz.2.le⟩⟩, hm⟩, .inr hdom⟩
  · obtain ⟨hR, hS⟩ := hRS.self_of_nhds
    obtain ⟨hdom, hzS, hz, hr, hs⟩ := localFacts t hR hS
    simp only [div_eq_mul_inv, sub_eq_add_neg] at hdom hz hzS hr hs
    have hD := signed_arccos_comp_deriv (K := -(√(a + -(b * c * d⁻¹)) * (√c * √(-d * c⁻¹))⁻¹))
      (nv t hS) hz (Heads.hasDerivAt_realEllipticE (Real.arccos (√(-d * c⁻¹) * |t|)) (b * c * (b * c + -(a * d))⁻¹))
    refine hD.congr_deriv ?_
    rw [hr, hs]
    have hq0 := (Real.sqrt_pos.2 hq).ne'
    have hc0 := (Real.sqrt_pos.2 hc).ne'
    have hz0 := (Real.sqrt_pos.2 hzS).ne'
    have hk0 := (Real.sqrt_pos.2 hdom.pos).ne'
    simp only [sub_eq_add_neg] at hk0 ⊢
    generalize √(1 + -(√(-d * c⁻¹) * |t|) ^ 2) = R at *
    generalize √(1 + -(b * c * (b * c + -(a * d))⁻¹ * Real.sin (Real.arccos (√(-d * c⁻¹) * |t|)) ^ 2)) = S at *
    generalize √(-d * c⁻¹) = q at *
    generalize √(a + -(b * c * d⁻¹)) = A at *
    field_simp

private noncomputable def signedAmplitudeSample : String → ℝ
  | "a" | "d" => -1
  | "b" => 1
  | "c" => 4
  | _ => -(3 / 2)

/-- The printed negative-argument amplitude crosses `π/2` at the sample, where
`m = 4/3`. Neither printed real elliptic head is defined along that path. -/
private theorem printed_amplitude_sample_not_defined :
    ¬Heads.RealEllipticEDomain (Real.arccos (-(3 / 4))) (4 / 3) := by
  rintro (h | h)
  · norm_num at h
  · have hlt := h.abs_lt (by norm_num)
    have hle : Real.arccos (-(3 / 4)) ≤ Real.pi / 2 := (le_abs_self _).trans hlt.le
    have := Real.arccos_le_pi_div_two.1 hle
    norm_num at this

/-- The new variants admit `a=-1, b=1, c=4, d=-1, x=-3/2`, where both roots
are positive and both integrands are nonzero. -/
private theorem signed_amplitude_forms_apply_real (reciprocal : Bool) :
    let r := if reciprocal then rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormSignedAmplitude
      else rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormSignedAmplitude
    let env := signedAmplitudeSample
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real env r.body ∧
      evalWithPowers FieldInterpretation.real PowerExtension.real env r.body ≠ 0 := by
  have hS : √(5 / 4 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hR : √(7 / 4 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  cases reciprocal <;>
    simp only [Bool.false_eq_true, ite_false, ite_true,
      rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormSignedAmplitude,
      rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormSignedAmplitude,
      rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormNondegenerate,
      rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate,
      List.take, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  all_goals
    read_rule
    norm_num [signedAmplitudeSample, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff,
      Real.rpow_intCast, Real.rpow_neg_one, hR, hS]

end OSR.Rubi
