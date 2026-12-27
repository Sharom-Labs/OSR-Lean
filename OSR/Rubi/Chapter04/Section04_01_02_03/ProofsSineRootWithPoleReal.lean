module

public import OSR.Rubi.Chapter04.Section04_01_02_03.ProofsRules010To018InClosedForm -- shake: keep (export reads the complex proof through this layout module)
import OSR.Toolkit.Elliptic
import OSR.Toolkit.EllipticPi
import OSR.Toolkit.EllipticSineWithPole
import OSR.Toolkit.FractionalRoots
import OSR.Toolkit.SubstitutionDomain
public import OSR.FractionalPower.PrincipalValues.Statement

@[expose] public section
noncomputable section

/-! # Two real elliptic charts for a sine root with an affine pole -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads Filter Topology

namespace SineRootWithPoleExpr

def mulE : Expr → Expr → Expr := .app2 .mul
def addE : Expr → Expr → Expr := .app2 .add
def negE (x : Expr) : Expr := mulE (.int (-1)) x
def subE (x y : Expr) : Expr := addE x (negE y)
def divE (x y : Expr) : Expr := mulE x (.pow y (.int (-1)))
def rootE (x : Expr) : Expr := .app2 .root x (.int 2)
def absE : Expr → Expr := .app1 .abs

def signG : Expr := divE (.var "g") (absE (.var "g"))
def angle : Expr := mulE signG (addE (.var "e") (mulE (.var "f") (.var "x")))
def sine : Expr := .app1 .sin angle
def cosine : Expr := .app1 .cos angle
def signedB : Expr := mulE signG (.var "b")
def signedD : Expr := mulE signG (.var "d")
def sumAB : Expr := addE (.var "a") signedB

def maximumChart : Expr :=
  let C := addE (.var "c") signedD
  let m := divE (subE signedB (.var "a")) sumAB
  let n := divE (subE signedD (.var "c")) C
  let φ := .app1 .arcsin (divE (negE cosine) (addE (.int 1) sine))
  let F := .head ⟨"rubi1", "EllipticF"⟩ (.args [φ, m])
  let Pfun := .head ⟨"rubi1", "EllipticPi"⟩ (.args [n, φ, m])
  mulE (divE (rootE (absE (.var "g"))) (mulE signG (.var "f")))
    (mulE (divE (.int 2) (mulE (rootE sumAB) C)) (addE (divE F n) (mulE (subE (.int 1) (divE (.int 1) n)) Pfun)))

def zeroChart : Expr :=
  let m := divE (subE (.var "a") signedB) (mulE (.int 2) (.var "a"))
  let n := divE (subE (.var "c") signedD) (mulE (.int 2) (.var "c"))
  let φ := .app1 .arcsin (rootE (divE (mulE (.int 2) sine) (addE (.int 1) sine)))
  let F := .head ⟨"rubi1", "EllipticF"⟩ (.args [φ, m])
  let Pfun := .head ⟨"rubi1", "EllipticPi"⟩ (.args [n, φ, m])
  mulE (divE (rootE (absE (.var "g"))) (mulE signG (.var "f")))
    (mulE (mulE (divE (rootE (.int 2)) (mulE (rootE (.var "a")) (subE (.var "c") signedD)))
      (divE cosine (absE cosine))) (subE Pfun F))

end SineRootWithPoleExpr

open SineRootWithPoleExpr

/-- Use the sin maximum as the amplitude anchor when its affine radicand is positive there. -/
def rubi04_01_02_03Rule010SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinClosedFormMaximumAnchor : CalculusRule := { rubi04_01_02_03Rule010SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinClosedForm with
  id := rubi04_01_02_03Rule010SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinClosedForm.id ++ "MaximumAnchor"
  conditions := .gt sumAB (.int 0) :: rubi04_01_02_03Rule010SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinClosedForm.conditions
  offCutComplex := []
  result := maximumChart
  description := "Real elliptic form anchored at the sine maximum" }

/-- The complementary chart anchors at a zero of the sine. -/
def rubi04_01_02_03Rule010SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinClosedFormZeroAnchor : CalculusRule := { rubi04_01_02_03Rule010SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinClosedForm with
  id := rubi04_01_02_03Rule010SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinClosedForm.id ++ "ZeroAnchor"
  conditions := .gt (.int 0) sumAB :: rubi04_01_02_03Rule010SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinClosedForm.conditions
  offCutComplex := []
  result := zeroChart
  description := "Real elliptic form anchored at a sine zero" }

private theorem affine_pole_coefficients {c d δ : ℝ} (h : c ^ 2 - d ^ 2 ≠ 0) (hδ : δ ^ 2 = 1) :
    c + δ * d ≠ 0 ∧ c - δ * d ≠ 0 := by
  have hh : (c + δ * d) * (c - δ * d) = c ^ 2 - d ^ 2 := by linear_combination -(d ^ 2) * hδ
  rw [← hh] at h
  exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩

private theorem normalized_sine_sign {g : ℝ} (hg : g ≠ 0) :
    (g / |g|) ^ 2 = 1 ∧ (∀ θ : ℝ, Real.sin (g / |g| * θ) = g / |g| * Real.sin θ) := by
  rcases lt_or_gt_of_ne hg with h | h
  · rw [abs_of_neg h, div_neg, div_self hg]; simp
  · rw [abs_of_pos h, div_self hg]; simp

private theorem affine_sine_split {a b s : ℝ} (h : a ^ 2 - b ^ 2 ≠ 0) (hs : 0 < s) (hs1 : s ≤ 1)
    (hR : 0 < a + b * s) : a + b ≠ 0 ∧ (a + b < 0 → 0 < a ∧ s < 1) := by
  refine ⟨fun hz => h (by linear_combination (a - b) * hz), fun hn => ⟨?_, ?_⟩⟩
  · by_contra! ha
    have he : a + b * s = (1 - s) * a + s * (a + b) := by ring
    rw [he] at hR
    linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hs1) ha, mul_neg_of_pos_of_neg hs hn]
  · refine lt_of_le_of_ne hs1 (fun hz => ?_)
    rw [hz, mul_one] at hR
    exact (not_lt_of_ge hn.le) hR

noncomputable def rubi04_01_02_03Rule010SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinClosedFormMaximumAnchor.heads : List HeadSemantics := [Heads.ellipticF, Heads.ellipticPi]

/-- Instance: `a = 3, b = 1`, `c = 4, d = f = g = 1`, `e = π/6`, `x = 0`. -/
theorem rubi04_01_02_03Rule010SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinClosedFormMaximumAnchor_holds_real :
    rubi04_01_02_03Rule010SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinClosedFormMaximumAnchor.HoldsForAllExponentsWithHeads rubi04_01_02_03Rule010SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinClosedFormMaximumAnchor.heads .real := by
  let R := rubi04_01_02_03Rule010SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinClosedFormMaximumAnchor
  refine ⟨by simp [R, rubi04_01_02_03Rule010SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinClosedFormMaximumAnchor.heads, AllHeadsHaveMeaning, Heads.ellipticF, Heads.ellipticPi], fun E hE => ?_⟩
  have HF := EllipticFHeadHasItsMeaning.real (fun h hh => hE h (by simp_all [R, rubi04_01_02_03Rule010SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinClosedFormMaximumAnchor.heads]))
  have HP := ReadsPi.real (fun h hh => hE h (by simp_all [R, rubi04_01_02_03Rule010SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinClosedFormMaximumAnchor.heads]))
  refine (InterpretationLaws.realWithHeads E).antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [R, rubi04_01_02_03Rule010SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinClosedFormMaximumAnchor, rubi04_01_02_03Rule010SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinClosedForm, maximumChart, zeroChart, signG, angle, sine, cosine, sumAB, signedB, signedD,
    mulE, addE, negE, subE, divE, rootE, absE] at hc hF ⊢
  read_real at hc hF ⊢
  have headF (φ m : ℝ) : E.head ⟨"rubi1", "EllipticF"⟩ [φ,m] = realEllipticF φ m := HF.val φ m
  have domF (φ m : ℝ) : E.headDefined ⟨"rubi1", "EllipticF"⟩ [φ,m] ↔ RealEllipticDomain φ m := HF.dom φ m
  have headPi (n φ m : ℝ) : E.head ⟨"rubi1", "EllipticPi"⟩ [n,φ,m] = realEllipticPi n φ m := (HP n φ m).1
  have domPi (n φ m : ℝ) : E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n,φ,m] ↔ RealEllipticPiDomain n φ m := (HP n φ m).2
  simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_neg_one_real,
    Option.some.injEq, exists_eq_left, Int.reduceLT, true_implies, Real.rpow_neg_one,
    neg_one_mul, ← sub_eq_add_neg, one_mul, headF, domF, headPi, domPi] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g at hc hF ⊢
  obtain ⟨⟨_, hAnchor⟩, _, hab, hcd, hg, hf, _, _, hc, _⟩ := hc
  let δ := g / |g|
  let B := δ * b
  let D := δ * d
  let θ := fun v : ℝ => δ * (e + f * v)
  have hG := abs_pos.mpr hg
  have hδ : δ ≠ 0 := div_ne_zero hg hG.ne'
  have ⟨hδ₂, hsine⟩ := normalized_sine_sign hg
  have hphase : HasDerivAt θ (δ * f) t := by
    simpa only [id, mul_one] using (((hasDerivAt_id t).const_mul f).const_add e).const_mul δ
  have hgn (v : ℝ) : g * Real.sin (e + f * v) = |g| * Real.sin (θ v) := by
    change _ = |g| * Real.sin (g / |g| * (e + f * v))
    rw [hsine]
    field_simp [hG.ne']
  have hRn (v : ℝ) : a + b * Real.sin (e + f * v) = a + B * Real.sin (θ v) := by
    change _ = a + δ * b * Real.sin (δ * (e + f * v))
    rw [hsine, show δ * b * (δ * Real.sin (e + f * v)) = δ ^ 2 * (b * Real.sin (e + f * v)) by ring,
      hδ₂, one_mul]
  have hLn (v : ℝ) : c + d * Real.sin (e + f * v) = c + D * Real.sin (θ v) := by
    change _ = c + δ * d * Real.sin (δ * (e + f * v))
    rw [hsine, show δ * d * (δ * Real.sin (e + f * v)) = δ ^ 2 * (d * Real.sin (e + f * v)) by ring,
      hδ₂, one_mul]
  have hd : ∀ᶠ v in 𝓝 t, 0 ≤ Real.sin (θ v) ∧ 0 < a + B * Real.sin (θ v) ∧ c + D * Real.sin (θ v) ≠ 0 := by
    filter_upwards [hF] with v hv
    rw [hgn, hRn, hLn] at hv
    exact ⟨nonneg_of_mul_nonneg_right (by simpa only [mul_comm] using hv.1) hG,
      pos_of_sqrt_ne (left_ne_zero_of_mul hv.2.2), right_ne_zero_of_mul hv.2.2⟩
  have hs : 0 < Real.sin (θ t) := by
    refine lt_of_le_of_ne hd.self_of_nhds.1 fun h0 => ?_
    have hcos : Real.cos (θ t) ≠ 0 := by
      intro hz
      have hh := Real.sin_sq_add_cos_sq (θ t)
      norm_num [← h0, hz] at hh
    have hh := pos_of_eventually_nonneg_of_hasDerivAt_ne_zero ((Real.hasDerivAt_sin (θ t)).comp t hphase)
      (mul_ne_zero hcos (mul_ne_zero hδ hf)) (hd.mono fun _ hv => hv.1)
    exact hh.ne' h0.symm
  have hsNear : ∀ᶠ v in 𝓝 t, 0 < Real.sin (θ v) :=
    (show ContinuousAt (fun v => Real.sin (θ v)) t by fun_prop) (eventually_gt_nhds hs)
  have ⟨hC, hN⟩ : c + D ≠ 0 ∧ c - D ≠ 0 := affine_pole_coefficients hcd hδ₂
  have hab' : a ^ 2 - B ^ 2 ≠ 0 := by dsimp only [B]; rwa [mul_pow, hδ₂, one_mul]
  have hδf := mul_ne_zero hδ hf
  have hR := hd.self_of_nhds.2.1
  have hL := hd.self_of_nhds.2.2
  let K := √|g| / (δ * f)
  have hsqrt : √(g * Real.sin (e + f * t)) = √|g| * √(Real.sin (θ t)) := by
    rw [hgn, Real.sqrt_mul hG.le]
  have hA : 0 < a + B := by simpa only [B, δ, div_eq_mul_inv] using hAnchor
  have hn : (D - c) / (c + D) ≠ 1 := by
    intro h
    have hh := (div_eq_iff hC).1 h
    exact hc (by linarith)
  have h := ((hasDerivAt_elliptic_sine_pole_maximum hA hC (sub_ne_zero.2 (sub_ne_zero.1 hN).symm) hn hs hR hL).comp t hphase).const_mul K
  refine ⟨_, _, h, ?_, ?_⟩
  · rw [hsqrt, hRn, hLn]
    dsimp only [K]
    field_simp [hδf, (Real.sqrt_pos.2 hR).ne', hL]
    simp only [D, mul_assoc]
  · filter_upwards [hsNear, hd] with v hv hvD
    have h1 : 0 < 1 + Real.sin (θ v) := by linarith
    have hbounds : -1 ≤ -Real.cos (θ v) / (1 + Real.sin (θ v)) ∧
        -Real.cos (θ v) / (1 + Real.sin (θ v)) ≤ 1 := by
      rw [le_div_iff₀ h1, div_le_iff₀ h1]
      constructor <;> linarith [Real.neg_one_le_cos (θ v), Real.cos_le_one (θ v)]
    have ⟨hPi, _⟩ := sine_maximum_pole_domains hA hC hn hv hvD.2.1 hvD.2.2
    have hFv := hPi.1
    refine ⟨?_, ?_⟩
    · have hN' : D - c ≠ 0 := sub_ne_zero.2 (sub_ne_zero.1 hN).symm
      have hden : (D - c) * (c + D)⁻¹ ≠ 0 := mul_ne_zero hN' (inv_ne_zero hC)
      repeat' first
        | exact hPi
        | exact hFv
        | exact hbounds
        | exact hG.ne'
        | exact hδf
        | exact hA.le
        | exact mul_ne_zero (Real.sqrt_pos.2 hA).ne' hC
        | exact hC
        | exact hden
        | exact Or.inr (Or.inl hG)
        | exact Or.inr (Or.inl hA)
        | exact Or.inr (Or.inl h1)
        | exact Or.inl ⟨-1, rfl, fun _ => hC⟩
        | apply And.intro
    · simp only [K, B, D, θ, δ, positiveSineAmplitude, zeroSineAmplitude, zeroSineArgument, div_eq_mul_inv,
        Function.comp_apply, Pi.sub_apply]

noncomputable def rubi04_01_02_03Rule010SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinClosedFormZeroAnchor.heads : List HeadSemantics := [Heads.ellipticF, Heads.ellipticPi]

/-- Instance: `a = 3, b = -4`, `c = 4, d = f = g = 1`, `e = π/6`, `x = 0`. -/
theorem rubi04_01_02_03Rule010SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinClosedFormZeroAnchor_holds_real :
    rubi04_01_02_03Rule010SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinClosedFormZeroAnchor.HoldsForAllExponentsWithHeads rubi04_01_02_03Rule010SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinClosedFormZeroAnchor.heads .real := by
  let R := rubi04_01_02_03Rule010SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinClosedFormZeroAnchor
  refine ⟨by simp [R, rubi04_01_02_03Rule010SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinClosedFormZeroAnchor.heads, AllHeadsHaveMeaning, Heads.ellipticF, Heads.ellipticPi], fun E hE => ?_⟩
  have HF := EllipticFHeadHasItsMeaning.real (fun h hh => hE h (by simp_all [R, rubi04_01_02_03Rule010SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinClosedFormZeroAnchor.heads]))
  have HP := ReadsPi.real (fun h hh => hE h (by simp_all [R, rubi04_01_02_03Rule010SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinClosedFormZeroAnchor.heads]))
  refine (InterpretationLaws.realWithHeads E).antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [R, rubi04_01_02_03Rule010SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinClosedFormZeroAnchor, rubi04_01_02_03Rule010SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinClosedForm, maximumChart, zeroChart, signG, angle, sine, cosine, sumAB, signedB, signedD,
    mulE, addE, negE, subE, divE, rootE, absE] at hc hF ⊢
  read_real at hc hF ⊢
  have headF (φ m : ℝ) : E.head ⟨"rubi1", "EllipticF"⟩ [φ,m] = realEllipticF φ m := HF.val φ m
  have domF (φ m : ℝ) : E.headDefined ⟨"rubi1", "EllipticF"⟩ [φ,m] ↔ RealEllipticDomain φ m := HF.dom φ m
  have headPi (n φ m : ℝ) : E.head ⟨"rubi1", "EllipticPi"⟩ [n,φ,m] = realEllipticPi n φ m := (HP n φ m).1
  have domPi (n φ m : ℝ) : E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n,φ,m] ↔ RealEllipticPiDomain n φ m := (HP n φ m).2
  simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_neg_one_real,
    Option.some.injEq, exists_eq_left, Int.reduceLT, true_implies, Real.rpow_neg_one,
    neg_one_mul, ← sub_eq_add_neg, one_mul, headF, domF, headPi, domPi] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g at hc hF ⊢
  obtain ⟨⟨_, hAnchor⟩, _, hab, hcd, hg, hf, _, _, hc, _⟩ := hc
  let δ := g / |g|
  let B := δ * b
  let D := δ * d
  let θ := fun v : ℝ => δ * (e + f * v)
  have hG := abs_pos.mpr hg
  have hδ : δ ≠ 0 := div_ne_zero hg hG.ne'
  have ⟨hδ₂, hsine⟩ := normalized_sine_sign hg
  have hphase : HasDerivAt θ (δ * f) t := by
    simpa only [id, mul_one] using (((hasDerivAt_id t).const_mul f).const_add e).const_mul δ
  have hgn (v : ℝ) : g * Real.sin (e + f * v) = |g| * Real.sin (θ v) := by
    change _ = |g| * Real.sin (g / |g| * (e + f * v))
    rw [hsine]
    field_simp [hG.ne']
  have hRn (v : ℝ) : a + b * Real.sin (e + f * v) = a + B * Real.sin (θ v) := by
    change _ = a + δ * b * Real.sin (δ * (e + f * v))
    rw [hsine, show δ * b * (δ * Real.sin (e + f * v)) = δ ^ 2 * (b * Real.sin (e + f * v)) by ring,
      hδ₂, one_mul]
  have hLn (v : ℝ) : c + d * Real.sin (e + f * v) = c + D * Real.sin (θ v) := by
    change _ = c + δ * d * Real.sin (δ * (e + f * v))
    rw [hsine, show δ * d * (δ * Real.sin (e + f * v)) = δ ^ 2 * (d * Real.sin (e + f * v)) by ring,
      hδ₂, one_mul]
  have hd : ∀ᶠ v in 𝓝 t, 0 ≤ Real.sin (θ v) ∧ 0 < a + B * Real.sin (θ v) ∧ c + D * Real.sin (θ v) ≠ 0 := by
    filter_upwards [hF] with v hv
    rw [hgn, hRn, hLn] at hv
    exact ⟨nonneg_of_mul_nonneg_right (by simpa only [mul_comm] using hv.1) hG,
      pos_of_sqrt_ne (left_ne_zero_of_mul hv.2.2), right_ne_zero_of_mul hv.2.2⟩
  have hs : 0 < Real.sin (θ t) := by
    refine lt_of_le_of_ne hd.self_of_nhds.1 fun h0 => ?_
    have hcos : Real.cos (θ t) ≠ 0 := by
      intro hz
      have hh := Real.sin_sq_add_cos_sq (θ t)
      norm_num [← h0, hz] at hh
    have hh := pos_of_eventually_nonneg_of_hasDerivAt_ne_zero ((Real.hasDerivAt_sin (θ t)).comp t hphase)
      (mul_ne_zero hcos (mul_ne_zero hδ hf)) (hd.mono fun _ hv => hv.1)
    exact hh.ne' h0.symm
  have hsNear : ∀ᶠ v in 𝓝 t, 0 < Real.sin (θ v) :=
    (show ContinuousAt (fun v => Real.sin (θ v)) t by fun_prop) (eventually_gt_nhds hs)
  have ⟨hC, hN⟩ : c + D ≠ 0 ∧ c - D ≠ 0 := affine_pole_coefficients hcd hδ₂
  have hab' : a ^ 2 - B ^ 2 ≠ 0 := by dsimp only [B]; rwa [mul_pow, hδ₂, one_mul]
  have hδf := mul_ne_zero hδ hf
  have hR := hd.self_of_nhds.2.1
  have hL := hd.self_of_nhds.2.2
  let K := √|g| / (δ * f)
  have hsqrt : √(g * Real.sin (e + f * t)) = √|g| * √(Real.sin (θ t)) := by
    rw [hgn, Real.sqrt_mul hG.le]
  have hA : a + B < 0 := by simpa only [B, δ, div_eq_mul_inv] using hAnchor
  have ⟨ha, hs1⟩ := (affine_sine_split hab' hs (Real.sin_le_one _) hR).2 hA
  have hn : (c - D) / (2 * c) ≠ 1 := by
    intro h
    have hh := (div_eq_iff (mul_ne_zero two_ne_zero hc)).1 h
    exact hC (by linarith)
  have h := ((hasDerivAt_elliptic_sine_pole_zero ha hc hN hn hs hs1 hR hL).comp t hphase).const_mul K
  refine ⟨_, _, h, ?_, ?_⟩
  · rw [hsqrt, hRn, hLn]
    dsimp only [K]
    field_simp [hδf, (Real.sqrt_pos.2 hR).ne', hL]
    simp only [D, mul_assoc]
  · filter_upwards [hsNear, hd] with v hv hvD
    have h1 : 0 < 1 + Real.sin (θ v) := by linarith
    have h2 := (affine_sine_split hab' hv (Real.sin_le_one _) hvD.2.1).2 hA |>.2
    have hbounds := zero_sine_argument_bounds hv h2
    have ⟨hPi, _⟩ := sine_zero_pole_domains ha hc hn hv h2 hvD.2.1 hvD.2.2
    have hFv := hPi.1
    have hcos : Real.cos (θ v) ≠ 0 := by
      intro hz
      have hh := Real.sin_sq_add_cos_sq (θ v)
      rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] at hh
      nlinarith [mul_pos (sub_pos.2 h2) h1]
    refine ⟨?_, ?_⟩
    · have hroot : 0 ≤ 2 * Real.sin (θ v) / (1 + Real.sin (θ v)) := by positivity
      have hden : √a * (c - D) ≠ 0 := mul_ne_zero (Real.sqrt_pos.2 ha).ne' hN
      repeat' first
        | exact hPi
        | exact hFv
        | exact hbounds
        | exact hG.ne'
        | exact hδf
        | exact ha.le
        | exact two_pos.le
        | exact hroot
        | exact hden
        | exact (abs_pos.mpr hcos).ne'
        | exact Or.inr (Or.inl hG)
        | exact Or.inr (Or.inl h1)
        | exact Or.inr (Or.inl (mul_pos two_pos ha))
        | exact Or.inl ⟨-1, rfl, fun _ => mul_ne_zero two_ne_zero hc⟩
        | apply And.intro
    · simp only [K, B, D, θ, δ, positiveSineAmplitude, zeroSineAmplitude, zeroSineArgument, div_eq_mul_inv,
        Function.comp_apply, Pi.sub_apply]

private noncomputable def poleSample (zero : Bool) (key : String) : ℝ :=
  if key = "a" then 3 else if key = "b" then (if zero then -4 else 1)
  else if key = "c" then 4 else if key = "e" then Real.pi / 6 else 1

private theorem pole_sample_body (E : HeadInterpretation ℝ) (zero : Bool) :
    let R := rubi04_01_02_03Rule010SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinClosedForm
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    ∀ᶠ v : ℝ in 𝓝 0, DefinedWithPowers I P (Function.update (poleSample zero) R.x v) R.body := by
  have hc : ContinuousAt (fun v : ℝ => Real.sin (Real.pi / 6 + v)) 0 := by fun_prop
  have h : ∀ᶠ v : ℝ in 𝓝 0, Real.sin (Real.pi / 6 + v) ∈ Set.Ioo (0 : ℝ) (3/4) :=
    hc (Ioo_mem_nhds (by simp [Real.sin_pi_div_six]) (by norm_num [Real.sin_pi_div_six]))
  filter_upwards [h] with v hv
  simp only [rubi04_01_02_03Rule010SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinClosedForm]
  read_real
  simp only [poleSample, String.reduceEq, ite_true, ite_false,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, one_mul]
  have hp : 0 < 3 + (if zero then (-4 : ℝ) else 1) * Real.sin (Real.pi / 6 + v) := by
    cases zero <;> simp only [Bool.false_eq_true, ite_false, ite_true, one_mul] <;>
      linarith [hv.1, hv.2]
  have hL : 0 < 4 + Real.sin (Real.pi / 6 + v) := by linarith [hv.1]
  exact ⟨hv.1.le, hp.le, .inr (.inl (mul_pos (Real.sqrt_pos.2 hp) hL))⟩

/-- At `a = 3, c = 4, b = d = f = g = 1`, `e = π/6`, `x = 0`,
Rubi's formula needs the real square root of `-cot(π/6)^2`. -/
theorem rubi04_01_02_03Rule010SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinClosedForm_not_holds_real :
    ¬ rubi04_01_02_03Rule010SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinClosedForm.HoldsForAllExponentsWithHeads rubi04_01_02_03Rule010SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinClosedForm.heads .real := by
  intro ⟨hs, h⟩
  let R := rubi04_01_02_03Rule010SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinClosedForm
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real rubi04_01_02_03Rule010SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinClosedForm.heads hs
  have hR : AntiderivativeHoldsForAllExponents _ _ R.x R.conditions R.body R.result := h E hE
  have hc : ∀ c ∈ R.conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (poleSample false) c := by
    simp only [R, rubi04_01_02_03Rule010SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinClosedForm]
    read_rule
    norm_num [poleSample, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, ConditionHoldsWithPowers,
      DefinedWithPowers, evalWithPowers, intValue?_two_real, realWithHeads_pow_eq, Real.rpow_two]
  have bad := (hR (poleSample false) hc 0 (pole_sample_body E false)).1.self_of_nhds
  simp only [R, rubi04_01_02_03Rule010SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinClosedForm] at bad
  read_real at bad
  have hneg : 0 ≤ -1 * Real.cot (Real.pi / 6) ^ (2 : ℝ) := by
    have hh := bad.1.1.1.1.2
    change 0 ≤ -1 * Real.cot (poleSample false "e" + poleSample false "f" * 0) ^ (2 : ℝ) at hh
    simpa only [poleSample, String.reduceEq, ite_true, ite_false, mul_zero, add_zero] using hh
  have hc0 : Real.cot (Real.pi / 6) ≠ 0 := by
    rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_six, Real.sin_pi_div_six]
    positivity
  exact (not_le_of_gt (sq_pos_of_ne_zero hc0)) (by simpa only [neg_one_mul, neg_nonneg, Real.rpow_two] using hneg)

theorem rubi04_01_02_03Rule010SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinClosedFormMaximumAnchor_applies_real (E : HeadInterpretation ℝ) :
    let R := rubi04_01_02_03Rule010SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinClosedFormMaximumAnchor
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    ∃ env : String → ℝ, (∀ c ∈ R.conditions, ConditionHoldsWithPowers I P env c) ∧
      ∀ᶠ v : ℝ in 𝓝 0, DefinedWithPowers I P (Function.update env R.x v) R.body := by
  refine ⟨poleSample false, ?_, pole_sample_body E false⟩
  simp only [rubi04_01_02_03Rule010SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinClosedFormMaximumAnchor, rubi04_01_02_03Rule010SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinClosedForm, sumAB, signedB, signG, absE, addE, mulE, divE]
  read_rule
  norm_num [poleSample, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, intValue?_two_real, intValue?_neg_one_real, realWithHeads_pow_eq,
    Real.rpow_two, Real.rpow_neg_one]

theorem rubi04_01_02_03Rule010SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinClosedFormZeroAnchor_applies_real (E : HeadInterpretation ℝ) :
    let R := rubi04_01_02_03Rule010SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinClosedFormZeroAnchor
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    ∃ env : String → ℝ, (∀ c ∈ R.conditions, ConditionHoldsWithPowers I P env c) ∧
      ∀ᶠ v : ℝ in 𝓝 0, DefinedWithPowers I P (Function.update env R.x v) R.body := by
  refine ⟨poleSample true, ?_, pole_sample_body E true⟩
  simp only [rubi04_01_02_03Rule010SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinClosedFormZeroAnchor, rubi04_01_02_03Rule010SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinClosedForm, sumAB, signedB, signG, absE, addE, mulE, divE]
  read_rule
  norm_num [poleSample, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, intValue?_two_real, intValue?_neg_one_real, realWithHeads_pow_eq,
    Real.rpow_two, Real.rpow_neg_one]

end OSR.Rubi
