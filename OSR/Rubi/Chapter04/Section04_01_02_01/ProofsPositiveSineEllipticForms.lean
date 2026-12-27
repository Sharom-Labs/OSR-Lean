module

public import OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRules076To081OfSqrtOfLinearInSinAndSqrtSinInClosedForm -- shake: keep (export reads the complex proof through this layout module)
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules083To088
import OSR.Toolkit.Elliptic
import OSR.Toolkit.EllipticPi
import OSR.Toolkit.EllipticPositiveSine
import OSR.Toolkit.FractionalRoots
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Real elliptic primitives through the maximum of the sine -/

namespace OSR.Rubi

namespace PositiveSineExpr

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads Filter Topology

def mulE : Expr → Expr → Expr := .app2 .mul
def addE : Expr → Expr → Expr := .app2 .add
def negE (x : Expr) : Expr := mulE (.int (-1)) x
def invE (x : Expr) : Expr := .pow x (.int (-1))
def rootE (x : Expr) : Expr := .app2 .root x (.int 2)
def angle : Expr := addE (.var "e") (mulE (.var "f") (.var "x"))
def amplitude : Expr := .app1 .arcsin
  (mulE (negE (.app1 .cos angle)) (invE (addE (.int 1) (.app1 .sin angle))))
def ellParam (a b : Expr) : Expr := mulE (addE b (negE a)) (invE (addE a b))
def firstKind (m : Expr) : Expr := .head ⟨"rubi1", "EllipticF"⟩ (.args [amplitude, m])
def thirdKind (m : Expr) : Expr := .head ⟨"rubi1", "EllipticPi"⟩ (.args [.int (-1), amplitude, m])

end PositiveSineExpr

open PositiveSineExpr
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads Filter Topology

private theorem positive_coefficients {a b d s : ℝ} (h : 0 < a ^ 2 - b ^ 2) (hr : 0 < a + b * s)
    (hs : |s| ≤ 1) (hd : 0 < (a + b) * d⁻¹) : 0 < a ∧ 0 < a + b ∧ 0 < d := by
  have hab : |b| < |a| := (sq_lt_sq).1 (by linarith)
  have hb : |b * s| ≤ |b| := by rw [abs_mul]; simpa using mul_le_mul_of_nonneg_left hs (abs_nonneg b)
  have ha : 0 < a := by
    by_contra! h0
    rw [abs_of_nonpos h0] at hab
    linarith [le_abs_self (b * s)]
  rw [abs_of_pos ha] at hab
  have ha' : 0 < a + b := by linarith [neg_abs_le b]
  exact ⟨ha, ha', inv_pos.1 (pos_of_mul_pos_right (by simpa only [mul_comm] using hd) ha'.le)⟩

private theorem sin_step (e f t : ℝ) :
    HasDerivAt (fun x => Real.sin (e + f * x)) (Real.cos (e + f * t) * f) t := by
  simpa only [Function.comp_def, id, mul_one] using (Real.hasDerivAt_sin (e + f * t)).comp t (((hasDerivAt_id t).const_mul f).const_add e)

private theorem ellipticPi_neg_one_domain {m φ : ℝ} (hm : m < 1) : RealEllipticPiDomain (-1) φ m := by
  refine ⟨realEllipticDomain_of_lt_one hm _, ?_, by norm_num⟩
  linarith [sq_nonneg (Real.sin φ)]

private theorem amplitude_bounds {θ : ℝ} (hs : 0 < Real.sin θ) :
    -1 ≤ -Real.cos θ * (1 + Real.sin θ)⁻¹ ∧ -Real.cos θ * (1 + Real.sin θ)⁻¹ ≤ 1 := by
  have hp : 0 < (1 + Real.sin θ)⁻¹ := inv_pos.2 (by linarith)
  have hl : -1 ≤ -Real.cos θ := by linarith [Real.cos_le_one θ]
  have hu : -Real.cos θ ≤ 1 := by linarith [Real.neg_one_le_cos θ]
  have h : (1 + Real.sin θ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  constructor
  · linarith [mul_le_mul_of_nonneg_right hl hp.le]
  · linarith [mul_le_mul_of_nonneg_right hu hp.le]

/-- Signed real elliptic amplitude, including the sine maximum. -/
def rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedFormSignedAmplitude : CalculusRule := { rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedForm with
  id := rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedForm.id ++ "SignedAmplitude"
  offCutComplex := []
  result :=
    let a := .var "c"; let b := .var "d"; let d := .var "b"
    let m := ellParam a b
    mulE (mulE (mulE (.int 2) (rootE d)) (invE (mulE (.var "f") (rootE (addE a b))))) (addE (mulE (.int 2) (thirdKind m)) (negE (firstKind m)))
  description := "Real elliptic form with signed sine amplitude" }

noncomputable def rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedFormSignedAmplitude.heads : List HeadSemantics := [Heads.ellipticF, Heads.ellipticPi]

/-- Instance: `c = 3, b = d = f = 1`, `e = π/2`, `x = 0`. -/
theorem rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedFormSignedAmplitude_holds_real :
    rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedFormSignedAmplitude.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedFormSignedAmplitude.heads .real := by
  let R := rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedFormSignedAmplitude
  refine ⟨by simp [R, rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedFormSignedAmplitude.heads, AllHeadsHaveMeaning, Heads.ellipticF, Heads.ellipticPi], fun E hE => ?_⟩
  have HF := EllipticFHeadHasItsMeaning.real (fun h hh => hE h (by simp_all [R, rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedFormSignedAmplitude.heads]))
  have HP := ReadsPi.real (fun h hh => hE h (by simp_all [R, rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedFormSignedAmplitude.heads]))
  refine (InterpretationLaws.realWithHeads E).antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [R, rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedFormSignedAmplitude, rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedForm, rootE, mulE, addE, negE, invE,
    angle, ellParam, amplitude, firstKind, thirdKind] at hc hF ⊢
  read_real at hc hF ⊢
  simp only [show (∀ n φ m, (FieldInterpretation.real.withHeadInterpretation E).ext.head
      ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = realEllipticPi n φ m) from fun n φ m => (HP n φ m).1] at ⊢
  simp only [show (∀ n φ m, (FieldInterpretation.real.withHeadInterpretation E).ext.headDefined
      ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔ RealEllipticPiDomain n φ m) from fun n φ m => (HP n φ m).2]
  have headF (φ m : ℝ) : E.head ⟨"rubi1", "EllipticF"⟩ [φ, m] = realEllipticF φ m := HF.val φ m
  have domF (φ m : ℝ) : E.headDefined ⟨"rubi1", "EllipticF"⟩ [φ, m] ↔ RealEllipticDomain φ m := HF.dom φ m
  simp only [headF, domF, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
    intValue?_neg_one_real, Option.some.injEq, exists_eq_left, Int.reduceLT, true_implies,
    Real.rpow_neg_one, neg_one_mul, ← sub_eq_add_neg, div_eq_mul_inv, one_mul] at hc hF ⊢
  generalize env "c" = a, env "d" = b, env "b" = d, env "e" = e, env "f" = f at hc hF ⊢
  obtain ⟨hD, ⟨_, hratio⟩, _, _, hf, _, _, _⟩ := hc
  let θ := fun v : ℝ => e + f * v
  let u := Real.sin (θ t)
  have hr : 0 < a + b * u := pos_of_sqrt_ne hF.self_of_nhds.2.2
  have ⟨ha, hA, hd⟩ := positive_coefficients hD hr (abs_le.2 ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩) hratio
  have hdu : 0 < d * u := by
    refine lt_of_le_of_ne hF.self_of_nhds.1 (fun hz => ?_)
    have hu0 := (mul_eq_zero.1 hz.symm).resolve_left hd.ne'
    have hcos : Real.cos (θ t) ≠ 0 := by
      intro h0
      have he := Real.sin_sq_add_cos_sq (θ t)
      change u ^ 2 + Real.cos (θ t) ^ 2 = 1 at he
      norm_num [hu0, h0] at he
    have hp := pos_of_eventually_nonneg_of_hasDerivAt_ne_zero ((sin_step e f t).const_mul d)
      (mul_ne_zero hd.ne' (mul_ne_zero hcos hf)) (hF.mono fun _ hv => hv.1)
    exact hp.ne' hz.symm
  have hs : 0 < u := pos_of_mul_pos_right (by simpa only [mul_comm] using hdu) hd.le
  have hnear : ∀ᶠ v in 𝓝 t, 0 < Real.sin (θ v) :=
    (show ContinuousAt (fun v => Real.sin (θ v)) t by fun_prop) (eventually_gt_nhds hs)
  have hm : (b - a) / (a + b) < 1 := (div_lt_one hA).2 (by linarith)
  have hθ : HasDerivAt θ f t := by simpa only [id, mul_one] using ((hasDerivAt_id t).const_mul f).const_add e
  have h := ((hasDerivAt_ellipticPi_weight_positive_sine ha hA hs hr).comp t hθ).const_mul
    (2 * √d * (f * √(a + b))⁻¹)
  refine ⟨_, _, h, ?_, ?_⟩
  · change √(d * u) * (√(a + b * u))⁻¹ = _
    rw [Real.sqrt_mul hd.le]
    rw [show Real.sin (θ t) = u from rfl]
    field_simp [(Real.sqrt_pos.2 hr).ne', (Real.sqrt_pos.2 hs).ne', hf, (Real.sqrt_pos.2 hA).ne']
  · filter_upwards [hnear] with v hv
    have hp : 0 < 1 + Real.sin (θ v) := by linarith
    have hbd := amplitude_bounds hv
    have hFv := realEllipticDomain_of_lt_one (by simpa [div_eq_mul_inv] using hm) (positiveSineAmplitude (θ v))
    have hPv := ellipticPi_neg_one_domain (by simpa [div_eq_mul_inv] using hm) (φ := positiveSineAmplitude (θ v))
    refine ⟨And.intro ⟨hd.le, hA.le, mul_ne_zero hf (Real.sqrt_pos.2 hA).ne'⟩
      (And.intro ?_ ?_), ?_⟩
    · exact And.intro ⟨⟨.inr (.inl hp), hbd⟩, .inr (.inl hA)⟩ hPv
    · exact And.intro ⟨⟨.inr (.inl hp), hbd⟩, .inr (.inl hA)⟩ hFv
    · simp only [positiveSineAmplitude, div_eq_mul_inv, Function.comp_apply, θ]


/-- Signed real elliptic amplitude, including the sine maximum. -/
def rubi04_01_02_01Rule085OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormSignedAmplitude : CalculusRule := { rubi04_01_02_01Rule085OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm with
  id := rubi04_01_02_01Rule085OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm.id ++ "SignedAmplitude"
  offCutComplex := []
  result :=
    let a := .var "a"; let b := .var "b"; let d := .var "d"
    let m := ellParam a b
    mulE (mulE (.int 2) (invE (mulE (mulE (.var "f") (rootE d)) (rootE (addE a b))))) (firstKind m)
  description := "Real elliptic form with signed sine amplitude" }

noncomputable def rubi04_01_02_01Rule085OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormSignedAmplitude.heads : List HeadSemantics := [Heads.ellipticF]

/-- Instance: `a = 3, b = d = f = 1`, `e = π/2`, `x = 0`. -/
theorem rubi04_01_02_01Rule085OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormSignedAmplitude_holds_real :
    rubi04_01_02_01Rule085OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormSignedAmplitude.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule085OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormSignedAmplitude.heads .real := by
  let R := rubi04_01_02_01Rule085OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormSignedAmplitude
  refine ⟨by simp [R, rubi04_01_02_01Rule085OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormSignedAmplitude.heads, AllHeadsHaveMeaning, Heads.ellipticF, Heads.ellipticPi], fun E hE => ?_⟩
  have HF := EllipticFHeadHasItsMeaning.real (fun h hh => hE h (by simpa [R, rubi04_01_02_01Rule085OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormSignedAmplitude.heads] using hh))
  refine (InterpretationLaws.realWithHeads E).antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [R, rubi04_01_02_01Rule085OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormSignedAmplitude, rubi04_01_02_01Rule085OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm, rootE, mulE, addE, negE, invE,
    angle, ellParam, amplitude, firstKind, thirdKind] at hc hF ⊢
  read_real at hc hF ⊢
  have headF (φ m : ℝ) : E.head ⟨"rubi1", "EllipticF"⟩ [φ, m] = realEllipticF φ m := HF.val φ m
  have domF (φ m : ℝ) : E.headDefined ⟨"rubi1", "EllipticF"⟩ [φ, m] ↔ RealEllipticDomain φ m := HF.dom φ m
  simp only [headF, domF, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
    intValue?_neg_one_real, Option.some.injEq, exists_eq_left, Int.reduceLT, true_implies,
    Real.rpow_neg_one, neg_one_mul, ← sub_eq_add_neg, div_eq_mul_inv, one_mul] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
  obtain ⟨hD, ⟨_, hratio⟩, _, _, _, hf, _⟩ := hc
  let θ := fun v : ℝ => e + f * v
  let u := Real.sin (θ t)
  have hr : 0 < a + b * u := pos_of_sqrt_ne (left_ne_zero_of_mul hF.self_of_nhds.2)
  have ⟨ha, hA, hd⟩ := positive_coefficients hD hr (abs_le.2 ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩) hratio
  have hdu : 0 < d * u := pos_of_sqrt_ne (right_ne_zero_of_mul hF.self_of_nhds.2)
  have hs : 0 < u := pos_of_mul_pos_right (by simpa only [mul_comm] using hdu) hd.le
  have hnear : ∀ᶠ v in 𝓝 t, 0 < Real.sin (θ v) :=
    (show ContinuousAt (fun v => Real.sin (θ v)) t by fun_prop) (eventually_gt_nhds hs)
  have hm : (b - a) / (a + b) < 1 := (div_lt_one hA).2 (by linarith)
  have hθ : HasDerivAt θ f t := by simpa only [id, mul_one] using ((hasDerivAt_id t).const_mul f).const_add e
  have h := ((hasDerivAt_ellipticF_positive_sine ha hA hs hr).comp t hθ).const_mul
    (2 * (f * √d * √(a + b))⁻¹)
  refine ⟨_, _, h, ?_, ?_⟩
  · change (√(a + b * u) * √(d * u))⁻¹ = _
    rw [Real.sqrt_mul hd.le]
    rw [show Real.sin (θ t) = u from rfl]
    field_simp [(Real.sqrt_pos.2 hr).ne', (Real.sqrt_pos.2 hs).ne', hf, (Real.sqrt_pos.2 hA).ne', (Real.sqrt_pos.2 hd).ne']
  · filter_upwards [hnear] with v hv
    have hp : 0 < 1 + Real.sin (θ v) := by linarith
    have hFv := realEllipticDomain_of_lt_one (by simpa [div_eq_mul_inv] using hm) (positiveSineAmplitude (θ v))
    refine ⟨And.intro ⟨⟨hd.le, hA.le⟩, mul_ne_zero (mul_ne_zero hf (Real.sqrt_pos.2 hd).ne') (Real.sqrt_pos.2 hA).ne'⟩
      (And.intro ⟨⟨.inr (.inl hp), amplitude_bounds hv⟩, .inr (.inl hA)⟩ hFv), ?_⟩
    simp only [positiveSineAmplitude, div_eq_mul_inv, Function.comp_apply, θ]

private noncomputable def sineSample (phase : ℝ) (key k : String) : ℝ :=
  if k = key then 3 else if k = "e" then phase else 1

private theorem sine_sample_positive {phase : ℝ} (h : 0 < Real.sin phase) :
    ∀ᶠ v : ℝ in 𝓝 0, 0 < Real.sin (phase + v) := by
  have hc : ContinuousAt (fun v : ℝ => Real.sin (phase + v)) 0 := by fun_prop
  exact hc (eventually_gt_nhds (by simpa only [add_zero] using h))

/-- The integrand is defined near zero at phase `π/6`, but the result takes the square root of `1 - csc(π/6) = -1`. -/
theorem rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedForm_not_holds_real :
    ¬ rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedForm.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedForm.heads .real := by
  intro ⟨hs, h⟩
  let R := rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedForm
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedForm.heads hs
  have hR : AntiderivativeHoldsForAllExponents _ _ R.x R.conditions R.body R.result := h E hE
  let env := sineSample (Real.pi / 6) "c"
  have hc : ∀ c ∈ R.conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) env c := by
    simp only [R, rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedForm]
    read_rule
    norm_num [env, sineSample, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_neg_one_real, intValue?_two_real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, realWithHeads_pow_eq, Real.rpow_two, Real.rpow_neg_one]
  have hf : ∀ᶠ v : ℝ in 𝓝 0, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update env R.x v) R.body := by
    filter_upwards [sine_sample_positive (by rw [Real.sin_pi_div_six]; norm_num)] with v hv
    simp only [R, rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedForm]
    read_real
    simp only [env, sineSample, String.reduceEq, ite_true, ite_false, one_mul,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.real]
    have hp : 0 < 3 + Real.sin (Real.pi / 6 + v) := by linarith
    exact ⟨hv.le, hp.le, .inr (.inl (Real.sqrt_pos.2 hp))⟩
  have bad := (hR env hc 0 hf).1.self_of_nhds
  simp only [R, rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedForm] at bad
  read_real at bad
  have hneg := bad.1.1.2.2
  norm_num [env, sineSample, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
    RealFunctions.csc, Real.cot, Real.sin_pi_div_six, Real.cos_pi_div_six] at hneg

theorem rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedFormSignedAmplitude_applies_real (E : HeadInterpretation ℝ) :
    let R := rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedFormSignedAmplitude
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    ∃ env : String → ℝ, (∀ c ∈ R.conditions, ConditionHoldsWithPowers I P env c) ∧
      ∀ᶠ v : ℝ in 𝓝 0, DefinedWithPowers I P (Function.update env R.x v) R.body := by
  refine ⟨sineSample (Real.pi / 2) "c", ?_, ?_⟩
  · simp only [rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedFormSignedAmplitude, rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedForm]
    read_rule
    norm_num [sineSample, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_neg_one_real, intValue?_two_real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, realWithHeads_pow_eq, Real.rpow_two, Real.rpow_neg_one]
  · filter_upwards [sine_sample_positive (by rw [Real.sin_pi_div_two]; norm_num)] with v hv
    simp only [rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedFormSignedAmplitude, rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedForm]
    read_real
    simp only [sineSample, String.reduceEq, ite_true, ite_false, one_mul,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.real]
    have hp : 0 < 3 + Real.sin (Real.pi / 2 + v) := by linarith
    exact ⟨hv.le, hp.le, .inr (.inl (Real.sqrt_pos.2 hp))⟩

/-- The integrand is defined near zero at phase `π/6`, but the result takes the square root of `-cot(π/6)^2 < 0`. -/
theorem rubi04_01_02_01Rule085OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm_not_holds_real :
    ¬ rubi04_01_02_01Rule085OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule085OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm.heads .real := by
  intro ⟨hs, h⟩
  let R := rubi04_01_02_01Rule085OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real rubi04_01_02_01Rule085OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm.heads hs
  have hR : AntiderivativeHoldsForAllExponents _ _ R.x R.conditions R.body R.result := h E hE
  let env := sineSample (Real.pi / 6) "a"
  have hc : ∀ c ∈ R.conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) env c := by
    simp only [R, rubi04_01_02_01Rule085OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm]
    read_rule
    norm_num [env, sineSample, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_neg_one_real, intValue?_two_real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, realWithHeads_pow_eq, Real.rpow_two, Real.rpow_neg_one]
  have hf : ∀ᶠ v : ℝ in 𝓝 0, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update env R.x v) R.body := by
    filter_upwards [sine_sample_positive (by rw [Real.sin_pi_div_six]; norm_num)] with v hv
    simp only [R, rubi04_01_02_01Rule085OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm]
    read_real
    simp only [env, sineSample, String.reduceEq, ite_true, ite_false, one_mul,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.real]
    have hp : 0 < 3 + Real.sin (Real.pi / 6 + v) := by linarith
    exact ⟨⟨hp.le, hv.le⟩, .inr (.inl (mul_pos (Real.sqrt_pos.2 hp) (Real.sqrt_pos.2 hv)))⟩
  have bad := (hR env hc 0 hf).1.self_of_nhds
  simp only [R, rubi04_01_02_01Rule085OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm] at bad
  read_real at bad
  have hneg := bad.1.1.1.2.2
  change 0 ≤ -1 * Real.cot (env "e" + env "f" * 0) ^ 2 at hneg
  have hc0 : Real.cot (env "e" + env "f" * 0) ≠ 0 := by
    change Real.cot (Real.pi / 6 + env "f" * 0) ≠ 0
    rw [mul_zero, add_zero, Real.cot_eq_cos_div_sin, Real.cos_pi_div_six, Real.sin_pi_div_six]
    positivity
  exact (not_le_of_gt (sq_pos_of_ne_zero hc0)) (by simpa only [neg_one_mul, neg_nonneg, Real.rpow_two] using hneg)

theorem rubi04_01_02_01Rule085OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormSignedAmplitude_applies_real (E : HeadInterpretation ℝ) :
    let R := rubi04_01_02_01Rule085OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormSignedAmplitude
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    ∃ env : String → ℝ, (∀ c ∈ R.conditions, ConditionHoldsWithPowers I P env c) ∧
      ∀ᶠ v : ℝ in 𝓝 0, DefinedWithPowers I P (Function.update env R.x v) R.body := by
  refine ⟨sineSample (Real.pi / 2) "a", ?_, ?_⟩
  · simp only [rubi04_01_02_01Rule085OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormSignedAmplitude, rubi04_01_02_01Rule085OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm]
    read_rule
    norm_num [sineSample, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_neg_one_real, intValue?_two_real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, realWithHeads_pow_eq, Real.rpow_two, Real.rpow_neg_one]
  · filter_upwards [sine_sample_positive (by rw [Real.sin_pi_div_two]; norm_num)] with v hv
    simp only [rubi04_01_02_01Rule085OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormSignedAmplitude, rubi04_01_02_01Rule085OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm]
    read_real
    simp only [sineSample, String.reduceEq, ite_true, ite_false, one_mul,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.real]
    have hp : 0 < 3 + Real.sin (Real.pi / 2 + v) := by linarith
    exact ⟨⟨hp.le, hv.le⟩, .inr (.inl (mul_pos (Real.sqrt_pos.2 hp) (Real.sqrt_pos.2 hv)))⟩

end OSR.Rubi
