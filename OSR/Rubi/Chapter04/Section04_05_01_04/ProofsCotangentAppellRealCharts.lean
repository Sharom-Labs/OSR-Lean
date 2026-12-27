module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_04.StatedRule011
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.WithExt
import OSR.Toolkit.AppellF1Calc
import OSR.Toolkit.EllipticRoot
import OSR.Toolkit.LawsWithHeads

noncomputable section

/-! Additional real forms of the cotangent Appell rule. They use `X` and `1/X` with
`X = a + b csc(c+d x) > 0`; their parameter poles cannot coincide when `n` is nonintegral. -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem zero_chart {E : HeadInterpretation ℝ}
    (H : AppellF1DerivativeLaws (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      realAppellF1 (· < 1))
    {a e d m n t Q : ℝ} {X Y : ℝ → ℝ} (ha : a < 0) (he : e ≠ 0) (hd : d ≠ 0)
    (hX : 0 < X t) (hY : (PowerExtension.realWithHeads E).powDefined (Y t) m)
    (hB : ¬IsNonpositiveInteger (n + (m + 1)/2))
    (hxd : HasDerivAt X Q t) (hyd : HasDerivAt Y (Y t * (X t-a)*Q/(X t*(X t-2*a))) t)
    (hQ : Q = -(X t-a)*Y t*d/e) (hY2 : Y t^2 * a^2 = e^2*X t*(X t-2*a)) :
    let P := PowerExtension.realWithHeads E
    let A := n + (m+1)/2
    let R := fun v => (1 - (2*a)⁻¹ * X v)
    HasDerivAt (fun v => -(2*e*d*A)⁻¹ *
      (P.pow (Y v) (m+1) * P.pow (X v) n * P.pow (R v) (-(m+1)/2) *
        realAppellF1 A ((1-m)/2) 1 ((2*a)⁻¹*X v) (a⁻¹*X v)))
      (P.pow (Y t) m * P.pow (X t) n) t := by
  dsimp only
  let P := PowerExtension.realWithHeads E
  let A := n+(m+1)/2
  let R := fun v => 1-(2*a)⁻¹*X v
  let Z := fun v => P.pow (Y v) (m+1) * P.pow (X v) n * P.pow (R v) (-(m+1)/2)
  have K := PowerDerivativeLaws.realWithHeads E
  have PA := PowerAlgebraLaws.real_with_heads E
  have hA : A ≠ 0 := fun h => hB ⟨0, by simpa using h⟩
  have hY0 := K.ne_zero _ _ hY
  have ha2 : 2*a < 0 := mul_neg_of_pos_of_neg two_pos ha
  have h₂ : (2*a)⁻¹ * X t < 1 := (mul_neg_of_neg_of_pos (inv_lt_zero.mpr ha2) hX).trans zero_lt_one
  have h₃ : a⁻¹ * X t < 1 := (mul_neg_of_neg_of_pos (inv_lt_zero.mpr ha) hX).trans zero_lt_one
  have hR : 0 < R t := sub_pos.mpr h₂
  have hXa : X t - 2*a ≠ 0 := (sub_pos.mpr (ha2.trans hX)).ne'
  have rD : HasDerivAt R (-(2*a)⁻¹ * Q) t := by
    simpa [R,neg_mul] using hxd.const_mul ((2*a)⁻¹) |>.const_sub 1
  have yD := K.hasDerivAt_comp_div (p := m+1) (K.defined_add_one hY) hyd
  have xD := K.hasDerivAt_comp_div (p := n) (.inl hX) hxd
  have wD := K.hasDerivAt_comp_div (p := -(m+1)/2) (.inl hR) rD
  have eR₀ : R t = (2*a-X t)/(2*a) := by
    dsimp [R]
    apply (eq_div_iff (mul_ne_zero two_ne_zero ha.ne)).2
    field_simp [ha.ne]
  have eS₀ : 1-a⁻¹*X t = (a-X t)/a := by
    apply (eq_div_iff ha.ne).2
    field_simp [ha.ne]
  have zD : HasDerivAt Z (A*(Z t * Q / X t)) t := by
    refine ((yD.fun_mul xD).fun_mul wD).congr_deriv ?_
    simp only [Z, A]
    generalize P.pow (Y t) (m+1) = y
    generalize P.pow (X t) n = x
    generalize P.pow (R t) (-(m+1)/2) = r
    have hRa : 2*a-X t ≠ 0 := sub_ne_zero.mpr (ne_of_lt (ha2.trans hX))
    rw [eR₀, div_div_eq_mul_div]
    generalize X t = w at hX hXa hRa ⊢
    rw [show 2*a-w=-(w-2*a) by ring]

    field_simp [hX.ne',hXa,hRa,hY0,ha.ne]
    ring_nf
    have hw : w - a * 2 ≠ 0 := by simpa [mul_comm a (2 : ℝ)] using hXa
    field_simp [hw]

    ring
  have h := (H.hasDerivAt_mul_left (w := X) (a := A) (b₁ := (1-m)/2) (b₂ := 1)
    (k₁ := (2 * a)⁻¹) (k₂ := a⁻¹) hB (.inl h₂) (.inl h₃) zD hxd (by field_simp [hX.ne'])).const_mul (-(2*e*d*A)⁻¹)
  refine h.congr_deriv ?_
  change -(2*e*d*A)⁻¹ * (A*(Z t*Q/X t) * (P.pow (R t) (-((1-m)/2)) * P.pow (1-a⁻¹*X t) (-1))) = _
  have eR := (PA.add (R t) (-(m+1)/2) (-((1-m)/2)) (.inl hR) (.inl hR)).2
  rw [show -(m+1)/2 + -((1-m)/2) = -1 by ring, K.pow_neg_one] at eR
  change -(2*e*d*A)⁻¹ * (A*((P.pow (Y t) (m+1) * P.pow (X t) n * P.pow (R t) (-(m+1)/2))*Q/X t) *
    (P.pow (R t) (-((1-m)/2)) * P.pow (1-a⁻¹*X t) (-1))) = _
  show _ = P.pow (Y t) m * P.pow (X t) n
  have eY : P.pow (Y t) (m+1) = P.pow (Y t) m * Y t := K.pow_add_one _ hY0
  have eS : P.pow (1-a⁻¹*X t) (-1) = (1-a⁻¹*X t)⁻¹ := K.pow_neg_one _
  rw [eY,eS]
  calc
    _ = -(2*e*d*A)⁻¹ * A * (P.pow (Y t) m * P.pow (X t) n) *
        (Y t * Q * (P.pow (R t) (-(m+1)/2) * P.pow (R t) (-((1-m)/2)))) /
        (X t * (1-a⁻¹*X t)) := by simp only [div_eq_mul_inv,mul_inv]; ring
    _ = _ := by
      rw [← eR, hQ]
      rw [eR₀,eS₀]
      have h₄ : a-X t ≠ 0 := sub_ne_zero.mpr (ne_of_lt (ha.trans hX))
      have h₅ : 2*a-X t ≠ 0 := sub_ne_zero.mpr (ne_of_lt (ha2.trans hX))
      generalize P.pow (Y t) m * P.pow (X t) n = F
      generalize X t = x at hX hXa h₄ h₅ hY2 ⊢
      generalize Y t = y at hY2 ⊢
      field_simp [he,hd,hA,ha.ne,hX.ne',h₄,h₅]
      linear_combination F*(x-a)*hY2

private theorem infinity_chart {E : HeadInterpretation ℝ}
    (H : AppellF1DerivativeLaws (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      realAppellF1 (· < 1))
    {a e d m n t Q : ℝ} {X Y : ℝ → ℝ} (ha : a ≠ 0) (he : e ≠ 0) (hd : d ≠ 0)
    (hX : 0 < X t) (hY : (PowerExtension.realWithHeads E).powDefined (Y t) m)
    (hB : ¬IsNonpositiveInteger (1-m-n))
    (hxd : HasDerivAt X Q t) (hyd : HasDerivAt Y (Y t * (X t-a)*Q/(X t*(X t-2*a))) t)
    (hQ : Q = -(X t-a)*Y t*d/e) (hY2 : Y t^2 * a^2 = e^2*X t*(X t-2*a)) :
    let P := PowerExtension.realWithHeads E
    let A := 1-m-n
    let R := fun v => (1 - (2*a) * (X v)⁻¹)
    HasDerivAt (fun v => a^2*(e*d*A)⁻¹ *
      (P.pow (Y v) (m+1) * P.pow (X v) (n-2) * P.pow (R v) (-(m+1)/2) *
        realAppellF1 A ((1-m)/2) 1 ((2*a)*(X v)⁻¹) (a*(X v)⁻¹)))
      (P.pow (Y t) m * P.pow (X t) n) t := by
  dsimp only
  let P := PowerExtension.realWithHeads E
  let A := 1-m-n
  let R := fun v => 1-(2*a)*(X v)⁻¹
  let Z := fun v => P.pow (Y v) (m+1) * P.pow (X v) (n-2) * P.pow (R v) (-(m+1)/2)
  have K := PowerDerivativeLaws.realWithHeads E
  have PA := PowerAlgebraLaws.real_with_heads E
  have hA : A ≠ 0 := fun h => hB ⟨0, by simpa using h⟩
  have hY0 := K.ne_zero _ _ hY
  have hg : 2*a < X t := by
    have hp := mul_pos (sq_pos_of_ne_zero hY0) (sq_pos_of_ne_zero ha)
    rw [hY2] at hp
    exact sub_pos.mp (pos_of_mul_pos_right hp (mul_nonneg (sq_nonneg e) hX.le))
  let W := fun v => (X v)⁻¹
  have wd : HasDerivAt W (-Q / (X t)^2) t := hxd.fun_inv hX.ne'
  have h₂ : (2*a) * W t < 1 := (div_lt_one hX).2 hg
  have h₃ : a * W t < 1 := (div_lt_one hX).2 (by linarith)
  have hR : 0 < R t := sub_pos.mpr h₂
  have hXa : X t - 2*a ≠ 0 := (sub_pos.mpr hg).ne'
  have rD : HasDerivAt R (-(2*a) * (-Q / (X t)^2)) t := by
    simpa [R,W,neg_mul] using (wd.const_mul (2*a)).const_sub 1
  have yD := K.hasDerivAt_comp_div (p := m+1) (K.defined_add_one hY) hyd
  have xD := K.hasDerivAt_comp_div (p := n-2) (.inl hX) hxd
  have wD := K.hasDerivAt_comp_div (p := -(m+1)/2) (.inl hR) rD
  have eR₀ : R t = (X t-2*a)/X t := by
    dsimp [R]
    apply (eq_div_iff hX.ne').2
    field_simp [hX.ne']
  have eS₀ : 1-a*W t = (X t-a)/X t := by
    dsimp [W]
    apply (eq_div_iff hX.ne').2
    field_simp [hX.ne']
  have zD : HasDerivAt Z (A*(-(Z t * Q / X t))) t := by
    refine ((yD.fun_mul xD).fun_mul wD).congr_deriv ?_
    simp only [Z, A]
    generalize P.pow (Y t) (m+1) = y
    generalize P.pow (X t) (n-2) = x
    generalize P.pow (R t) (-(m+1)/2) = r
    rw [eR₀, div_div_eq_mul_div]
    generalize X t = w at hX hXa ⊢
    field_simp [hX.ne',hXa,hY0]
    ring_nf
    have hw : w - a * 2 ≠ 0 := by simpa [mul_comm a (2 : ℝ)] using hXa
    field_simp [hw]
    ring
  have hσ : Z t * (-Q / X t^2) = -(Z t*Q/X t) * W t := by
    dsimp [W]
    field_simp [hX.ne']
  have h := (H.hasDerivAt_mul_left (w := W) (a := A) (b₁ := (1-m)/2) (b₂ := 1)
    (k₁ := 2*a) (k₂ := a) hB (.inl h₂) (.inl h₃) zD wd hσ).const_mul (a^2*(e*d*A)⁻¹)
  refine h.congr_deriv ?_
  change (a^2*(e*d*A)⁻¹) * (A*(-(Z t*Q/X t)) * (P.pow (R t) (-((1-m)/2)) * P.pow (1-a*W t) (-1))) = _
  have eR := (PA.add (R t) (-(m+1)/2) (-((1-m)/2)) (.inl hR) (.inl hR)).2
  rw [show -(m+1)/2 + -((1-m)/2) = -1 by ring, K.pow_neg_one] at eR
  simp only [Z]
  show _ = P.pow (Y t) m * P.pow (X t) n
  have eY : P.pow (Y t) (m+1) = P.pow (Y t) m * Y t := K.pow_add_one _ hY0
  have eS : P.pow (1-a*W t) (-1) = (1-a*W t)⁻¹ := K.pow_neg_one _
  have eX := (PA.add (X t) (n-2) (2:ℝ) (.inl hX) (.inl hX)).2
  rw [show n-2+(2:ℝ)=n by ring, K.pow_two] at eX
  rw [eY,eS,eX]
  calc
    _ = -(a^2*(e*d*A)⁻¹) * A * (P.pow (Y t) m * P.pow (X t) (n-2)) *
        (Y t * Q * (P.pow (R t) (-(m+1)/2) * P.pow (R t) (-((1-m)/2)))) /
        (X t * (1-a*W t)) := by simp only [div_eq_mul_inv,mul_inv]; ring
    _ = _ := by
      rw [← eR, hQ,eR₀,eS₀]
      have h₄ : X t-a ≠ 0 := sub_ne_zero.mpr (ne_of_gt (show a < X t by linarith))
      generalize P.pow (Y t) m = F
      generalize P.pow (X t) (n-2) = G
      generalize X t = x at hX hXa h₄ hY2 ⊢
      generalize Y t = y at hY2 ⊢
      simp only [div_eq_mul_inv, mul_inv, inv_inv]
      field_simp [he,hd,hA,ha,hX.ne',h₄,hXa]
      ring_nf
      have hw : -(a * 2) + x ≠ 0 := by convert hXa using 1; ring
      field_simp [hw]

      linear_combination F*G*hY2

/-- At least one of the two negative-`a` formulas has no Appell parameter pole. -/
public theorem cotangent_appell_negative_pole_cover {m n : ℝ} (hn : ∀ k : ℤ, n ≠ k) :
    ¬IsNonpositiveInteger (n+(m+1)/2) ∨ ¬IsNonpositiveInteger (1-m-n) := by
  by_contra! h
  rcases h with ⟨⟨j,hj⟩,⟨k,hk⟩⟩
  apply hn (-2 - (k : ℤ) - 2 * (j : ℤ))
  push_cast
  linarith

/-- The reciprocal formula also covers the poles of the printed formula in the positive-`a` range. -/
public theorem cotangent_appell_positive_pole_cover {m n : ℝ} (hn : ∀ k : ℤ, n ≠ k) :
    ¬IsNonpositiveInteger ((m+1)/2) ∨ ¬IsNonpositiveInteger (1-m-n) := by
  by_contra! h
  rcases h with ⟨⟨j,hj⟩,⟨k,hk⟩⟩
  apply hn (2 + 2*(j : ℤ) + (k : ℤ))
  push_cast
  linarith

private theorem cotangent_real_parameters {a b c d e t : ℝ}
    (ha : a ≠ 0) (he : e ≠ 0) (h : a ^ 2 + -b ^ 2 = 0)
    (hs : Real.sin (c+d*t) ≠ 0) (hX : 0 < a+b*(Real.sin (c+d*t))⁻¹)
    (hY0 : e*(Real.cos (c+d*t)*(Real.sin (c+d*t))⁻¹) ≠ 0) :
    let X := fun v => a+b*(Real.sin (c+d*v))⁻¹
    let Y := fun v => e*(Real.cos (c+d*v)*(Real.sin (c+d*v))⁻¹)
    let Q := -(X t-a)*Y t*d/e
    HasDerivAt X Q t ∧ HasDerivAt Y (Y t*(X t-a)*Q/(X t*(X t-2*a))) t ∧
      Y t ^ 2 * a ^ 2 = e ^ 2 * X t * (X t - 2*a) := by
  dsimp only
  let θ := fun v => c+d*v
  let X := fun v => a+b*(Real.sin (θ v))⁻¹
  let Y := fun v => e*(Real.cos (θ v)*(Real.sin (θ v))⁻¹)
  let Q := -(X t-a)*Y t*d/e
  change 0 < X t at hX
  have hθ : HasDerivAt θ d t := by simpa [θ] using ((hasDerivAt_id' t).const_mul d).const_add c
  have hS := (hθ.sin.fun_inv hs)
  have hy := (hθ.cos.fun_mul hS).const_mul e
  have hx : HasDerivAt X Q t := by
    refine ((hS.const_mul b).const_add a).congr_deriv ?_
    dsimp only [X,Y,Q,θ]
    field_simp [he,hs]
    ring
  have hy2 (v : ℝ) (hv : Real.sin (θ v) ≠ 0) : Y v^2*a^2 = e^2*X v*(X v-2*a) := by
    have hsc := Real.sin_sq_add_cos_sq (θ v)
    simp only [X,Y]
    generalize Real.sin (θ v) = s at hv hsc ⊢
    generalize Real.cos (θ v) = k at hsc ⊢
    field_simp [hv]
    linear_combination a^2*hsc+h
  have hY2 := hy2 t hs
  change Y t ≠ 0 at hY0
  have hXa : X t-2*a ≠ 0 := fun h0 =>
    (mul_ne_zero (pow_ne_zero 2 hY0) (pow_ne_zero 2 ha)) (hY2.trans (by rw [h0]; ring))
  have hsn : ∀ᶠ v in 𝓝 t, Real.sin (θ v) ≠ 0 := hθ.sin.continuousAt.eventually_ne hs
  have d₁ := (hy.fun_pow 2).mul_const (a^2)
  have d₂ := ((hx.fun_mul (hx.sub_const (2*a))).const_mul (e^2)).congr_of_eventuallyEq
    (hsn.mono fun v hv => (hy2 v hv).trans (by ring))
  have H := d₁.unique d₂
  change HasDerivAt X Q t ∧ HasDerivAt Y (Y t*(X t-a)*Q/(X t*(X t-2*a))) t ∧ _
  refine ⟨hx,hy.congr_deriv ?_,hY2⟩
  generalize e * ((-Real.sin (θ t) * d) * (Real.sin (θ t))⁻¹ +
    Real.cos (θ t) * (-(Real.cos (θ t) * d) / Real.sin (θ t)^2)) = D at H ⊢
  change (2:ℝ) * (Y t)^(2-1:ℕ) * D * a^2 = _ at H
  norm_num at H
  generalize Q = q at H ⊢
  generalize X t = x at hX hXa hY2 H ⊢
  generalize Y t = y at hY0 hY2 H ⊢
  apply (eq_div_iff (mul_ne_zero hX.ne' hXa)).2
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 ha) hY0)
  linear_combination x*(x-2*a)/2*H-(x-a)*q*hY2

@[expose] public section

def cotRealParameter (reciprocal : Bool) : Expr :=
  let m := Expr.var "m"
  let n := Expr.var "n"
  if reciprocal then .app2 .sub (.app2 .sub (.int 1) m) n
  else .app2 .add n (.app2 .div (.app2 .add m (.int 1)) (.int 2))

def cotRealAppell (reciprocal : Bool) : Expr :=
  let a := Expr.var "a"
  let d := Expr.var "d"
  let e := Expr.var "e"
  let m := Expr.var "m"
  let n := Expr.var "n"
  let u := Expr.app2 .add (.var "c") (.app2 .mul d (.var "x"))
  let y := Expr.app2 .mul e (.app1 .cot u)
  let x := Expr.app2 .add a (.app2 .mul (.var "b") (.app1 .csc u))
  let α := cotRealParameter reciprocal
  let half := Expr.app2 .div (.app1 .neg (.app2 .add m (.int 1))) (.int 2)
  let β := Expr.app2 .div (.app2 .sub (.int 1) m) (.int 2)
  let q := Expr.app2 .mul (.int 2) a
  let x₁ := if reciprocal then Expr.app2 .div q x else Expr.app2 .div x q
  let x₂ := if reciprocal then Expr.app2 .div a x else Expr.app2 .div x a
  let qn := if reciprocal then Expr.app2 .sub n (.int 2) else n
  let p := Expr.app2 .mul (.app2 .mul (.pow y (.app2 .add m (.int 1))) (.pow x qn))
    (.pow (.app2 .sub (.int 1) x₁) half)
  let F := Expr.head ⟨"rubi1", "AppellF1"⟩ (.args [α, β, .int 1, .app2 .add α (.int 1), x₁, x₂])
  let ed := Expr.app2 .mul e d
  let k := if reciprocal then Expr.app2 .div (.pow a (.int 2)) (.app2 .mul ed α)
    else Expr.app1 .neg (.app2 .div (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) e) d) α))
  .app2 .mul k (.app2 .mul p F)

def cotRealAppellVariant (reciprocal : Bool) (id : String) : CalculusRule :=
  { rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedForm with
    id := id
    conditions := rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedForm.conditions ++
      (if reciprocal then [] else [.gt (.int 0) (.var "a")]) ++ [.or (.nint (cotRealParameter reciprocal)) (.gt (cotRealParameter reciprocal) (.int 0))]
    result := cotRealAppell reciprocal }

/-- The negative-`a` closed form with Appell arguments proportional to `X`. -/
def rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedFormNegativeZeroChart : CalculusRule :=
  cotRealAppellVariant false "integration.rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedFormNegativeZeroChart"

noncomputable def rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedFormNegativeZeroChart.heads : List HeadSemantics := [Heads.appellF1]

theorem rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedFormNegativeZeroChart_holds_real :
    rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedFormNegativeZeroChart.HoldsForAllExponentsWithHeads
      rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedFormNegativeZeroChart.heads .real := by
  refine ⟨appellF1_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  let P := PowerExtension.realWithHeads E
  have K := PowerDerivativeLaws.realWithHeads E
  have H := AppellF1DerivativeLaws.real (List.mem_singleton_self _) hE
  have hhead (a b c d x y : ℝ) : E.head ⟨"rubi1", "AppellF1"⟩ [a,b,c,d,x,y] = realAppellF1 a b c x y := H.head a b c d x y
  have hdom (a b c d x y : ℝ) : E.headDefined ⟨"rubi1", "AppellF1"⟩ [a,b,c,d,x,y] ↔
      AppellF1Domain (· < 1) a b c d x y := H.dom a b c d x y
  simp [rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedFormNegativeZeroChart, cotRealAppellVariant, rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedForm, cotRealParameter, cotRealAppell,
    ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    K.pow_two, intValue?_two_real, intValue?_eq_some_iff, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, hhead,hdom] at hcs hF ⊢
  generalize env "e" = e, env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨hab, hn, he, hd, -, ha0, -, ha, hA⟩ := hcs
  have hB : ¬IsNonpositiveInteger (n+(m+1)/2) :=
    hA.elim (fun h => Hypergeometric2F1DerivativeLaws.not_isNonpositiveInteger_of_ne_intCast h) fun h => H.pos _ (by change 0 < _; linarith)
  have hm : (n+(m+1)/2) ≠ 0 := fun h => hB ⟨0, by rw [h]; simp⟩
  let X := fun v => a+b*(Real.sin (c+d*v))⁻¹
  let Y := fun v => e*(Real.cos (c+d*v)*(Real.sin (c+d*v))⁻¹)
  have hs : ∀ᶠ v in 𝓝 t, Real.sin (c+d*v) ≠ 0 := hF.2.1
  have hy : ∀ᶠ v in 𝓝 t, P.powDefined (Y v) m := by simpa [Y, Real.cot_eq_cos_div_sin,div_eq_mul_inv] using hF.1.2
  have hx : ∀ᶠ v in 𝓝 t, 0 < X v := by
    filter_upwards [hF.2.2] with v hv
    simpa [X,RealFunctions.csc,one_div] using hv.resolve_right (fun h => h.2.elim hn)
  obtain ⟨hxd,hyd,hY2⟩ := cotangent_real_parameters ha0 he hab hs.self_of_nhds hx.self_of_nhds (K.ne_zero _ _ hy.self_of_nhds)
  have hD := zero_chart H ha he hd hx.self_of_nhds hy.self_of_nhds hB hxd hyd rfl hY2
  have hx' : ∀ᶠ v in 𝓝 t, 0 < a + b * RealFunctions.csc (c+d*v) := by simpa [X,RealFunctions.csc,one_div] using hx
  have hy' := hF.1.2.mono fun _ h => K.defined_add_one h
  refine ⟨⟨⟨⟨he,hd⟩,hm⟩,⟨⟨⟨hs,hy'⟩,hs,hx'.mono (fun _ h => .inl h)⟩,
    ⟨⟨hs,ha0⟩,?_⟩⟩,⟨hs,ha0⟩,?_⟩, ?_⟩
  · filter_upwards [hx'] with v h
    exact .inl (sub_pos.mpr ((div_neg_of_pos_of_neg h (mul_neg_of_pos_of_neg two_pos ha)).trans zero_lt_one))
  · filter_upwards [hx'] with v h
    exact ⟨rfl,hB,.inl ((div_neg_of_pos_of_neg h (mul_neg_of_pos_of_neg two_pos ha)).trans zero_lt_one),.inl ((div_neg_of_pos_of_neg h ha).trans zero_lt_one)⟩
  · simp only [RealFunctions.csc,Real.cot_eq_cos_div_sin,one_div,div_eq_mul_inv,one_mul]
    change HasDerivAt _ (P.pow (Y t) m * P.pow (X t) n) t
    refine hD.congr_of_eventuallyEq (.of_forall fun v => ?_)
    dsimp only
    simp only [mul_comm ((2*a)⁻¹) (X v), mul_comm a⁻¹ (X v)]
    simp only [X,Y,RealFunctions.csc,Real.cot_eq_cos_div_sin,one_div,div_eq_mul_inv,neg_add_rev,one_mul,mul_inv]
    ring

/-- The closed form with arguments proportional to `1/X`, for either sign of `a`. -/
def rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedFormReciprocalChart : CalculusRule :=
  cotRealAppellVariant true "integration.rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedFormReciprocalChart"

noncomputable def rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedFormReciprocalChart.heads : List HeadSemantics := [Heads.appellF1]

theorem rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedFormReciprocalChart_holds_real :
    rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedFormReciprocalChart.HoldsForAllExponentsWithHeads
      rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedFormReciprocalChart.heads .real := by
  refine ⟨appellF1_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  let P := PowerExtension.realWithHeads E
  have K := PowerDerivativeLaws.realWithHeads E
  have H := AppellF1DerivativeLaws.real (List.mem_singleton_self _) hE
  have hhead (a b c d x y : ℝ) : E.head ⟨"rubi1", "AppellF1"⟩ [a,b,c,d,x,y] = realAppellF1 a b c x y := H.head a b c d x y
  have hdom (a b c d x y : ℝ) : E.headDefined ⟨"rubi1", "AppellF1"⟩ [a,b,c,d,x,y] ↔
      AppellF1Domain (· < 1) a b c d x y := H.dom a b c d x y
  simp [rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedFormReciprocalChart, cotRealAppellVariant, rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedForm, cotRealParameter, cotRealAppell,
    ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    K.pow_two, intValue?_two_real, intValue?_eq_some_iff, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, hhead,hdom] at hcs hF ⊢
  generalize env "e" = e, env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨hab, hn, he, hd, -, ha0, -, hA⟩ := hcs
  have hB : ¬IsNonpositiveInteger (1-m-n) :=
    hA.elim (fun h => Hypergeometric2F1DerivativeLaws.not_isNonpositiveInteger_of_ne_intCast h) fun h => H.pos _ (by change 0 < _; linarith)
  have hm : (1-m-n) ≠ 0 := fun h => hB ⟨0, by rw [h]; simp⟩
  let X := fun v => a+b*(Real.sin (c+d*v))⁻¹
  let Y := fun v => e*(Real.cos (c+d*v)*(Real.sin (c+d*v))⁻¹)
  have hs : ∀ᶠ v in 𝓝 t, Real.sin (c+d*v) ≠ 0 := hF.2.1
  have hy : ∀ᶠ v in 𝓝 t, P.powDefined (Y v) m := by simpa [Y, Real.cot_eq_cos_div_sin,div_eq_mul_inv] using hF.1.2
  have hx : ∀ᶠ v in 𝓝 t, 0 < X v := by
    filter_upwards [hF.2.2] with v hv
    simpa [X,RealFunctions.csc,one_div] using hv.resolve_right (fun h => h.2.elim hn)
  obtain ⟨hxd,hyd,hY2⟩ := cotangent_real_parameters ha0 he hab hs.self_of_nhds hx.self_of_nhds (K.ne_zero _ _ hy.self_of_nhds)
  have hD := infinity_chart H ha0 he hd hx.self_of_nhds hy.self_of_nhds hB hxd hyd rfl hY2
  have hx' : ∀ᶠ v in 𝓝 t, 0 < a + b * RealFunctions.csc (c+d*v) := by simpa [X,RealFunctions.csc,one_div] using hx
  have hlarge : ∀ᶠ v in 𝓝 t, 2*a < a+b*RealFunctions.csc (c+d*v) := by
    filter_upwards [hs,hx,hy] with v hS hX hY
    have hy0 := K.ne_zero _ _ hY
    obtain ⟨_,_,heq⟩ := cotangent_real_parameters ha0 he hab hS hX hy0
    have hp := mul_pos (sq_pos_of_ne_zero hy0) (sq_pos_of_ne_zero ha0)
    change Y v ^ 2 * a ^ 2 = e^2*X v*(X v-2*a) at heq
    rw [heq] at hp
    have h := sub_pos.mp (pos_of_mul_pos_right hp (mul_nonneg (sq_nonneg e) hX.le))
    simpa [X,RealFunctions.csc,one_div] using h
  have hy' := hF.1.2.mono fun _ h => K.defined_add_one h
  refine ⟨⟨⟨⟨he,hd⟩,hm⟩,⟨⟨⟨hs,hy'⟩,hs,hx'.mono (fun _ h => .inl h)⟩,
    ⟨⟨hs,hx'.mono (fun _ h => h.ne')⟩,?_⟩⟩,⟨hs,hx'.mono (fun _ h => h.ne')⟩,?_⟩, ?_⟩
  · filter_upwards [hx',hlarge] with v h hl
    exact .inl (sub_pos.mpr ((div_lt_one h).2 hl))
  · filter_upwards [hx',hlarge] with v h hl
    exact ⟨rfl,hB,.inl ((div_lt_one h).2 hl),.inl ((div_lt_one h).2 (by linarith))⟩
  · simp only [RealFunctions.csc,Real.cot_eq_cos_div_sin,one_div,div_eq_mul_inv,one_mul]
    change HasDerivAt _ (P.pow (Y t) m * P.pow (X t) n) t
    refine hD.congr_of_eventuallyEq (.of_forall fun v => ?_)
    dsimp only
    simp only [X,Y,RealFunctions.csc,Real.cot_eq_cos_div_sin,one_div,div_eq_mul_inv,neg_add_rev,one_mul,mul_inv]

end

end OSR.Rubi
