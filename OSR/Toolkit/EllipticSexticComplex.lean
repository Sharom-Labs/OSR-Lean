module

public import OSR.Heads.EllipticE
public import OSR.Toolkit.BranchCuts
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import OSR.FractionalPower.WithExt -- shake: keep (power derivative laws)
import OSR.SymbolicDerivative.ComplexInverseFunctions
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.EllipticPiQuartic
import OSR.Toolkit.EllipticRoot
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.InverseAngles

@[expose] public section
noncomputable section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower OSR.Heads Filter Topology

/-- The arccos cut radicand and the elliptic kernel in the same sextic coordinate.
    Reusing the arccos radicand in the prefactor avoids any splitting of principal roots. -/
theorem hasDerivAt_elliptic_sextic_arccos_complex {a k ρ t : ℂ} (hρ : ρ ^ 2 = 3)
    (hk : k ≠ 0) (ha : a ≠ 0)
    (hW : 4 * ρ * (k * t ^ 2) * (1 + k * t ^ 2) / (1 + (1 + ρ) * (k * t ^ 2)) ^ 2 ∈ Complex.slitPlane)
    (hB : (1 - k * t ^ 2 + (k * t ^ 2) ^ 2) / (1 + (1 + ρ) * (k * t ^ 2)) ^ 2 ∈ Complex.slitPlane)
    (hf : a * (1 + (k * t ^ 2) ^ 3) ∈ Complex.slitPlane) :
    let u := fun x : ℂ => k * x ^ 2
    let D := fun x : ℂ => 1 + (1 + ρ) * u x
    let W := fun x : ℂ => 4 * ρ * u x * (1 + u x) / D x ^ 2
    let B := fun x : ℂ => (1 - u x + u x ^ 2) / D x ^ 2
    let f := fun x : ℂ => a * (1 + u x ^ 3)
    let φ := fun x : ℂ => ComplexFunctions.arccos ((1 + (1 - ρ) * u x) / D x)
    let G := fun x : ℂ => x * (1 + u x) * ComplexFunctions.sqrt (B x) /
      (ComplexFunctions.sqrt (f x) * ComplexFunctions.sqrt (W x))
    let m := (2 + ρ) / 4
    ComplexEllipticFDomain (φ t) m ∧ ComplexEllipticEDomain (φ t) m ∧
    HasDerivAt (fun x => G x * complexEllipticF (φ x) m) (ComplexFunctions.sqrt (f t))⁻¹ t ∧
    HasDerivAt (fun x => G x * complexEllipticE (φ x) m) (B t * (ComplexFunctions.sqrt (f t))⁻¹) t := by
  dsimp only
  let u := fun x : ℂ => k * x ^ 2
  let D := fun x : ℂ => 1 + (1 + ρ) * u x
  let W := fun x : ℂ => 4 * ρ * u x * (1 + u x) / D x ^ 2
  let B := fun x : ℂ => (1 - u x + u x ^ 2) / D x ^ 2
  let f := fun x : ℂ => a * (1 + u x ^ 3)
  let y := fun x : ℂ => (1 + (1 - ρ) * u x) / D x
  let φ := fun x : ℂ => ComplexFunctions.arccos (y x)
  let G := fun x : ℂ => x * (1 + u x) * ComplexFunctions.sqrt (B x) /
    (ComplexFunctions.sqrt (f x) * ComplexFunctions.sqrt (W x))
  let m := (2 + ρ) / 4
  change W t ∈ Complex.slitPlane at hW
  change B t ∈ Complex.slitPlane at hB
  change f t ∈ Complex.slitPlane at hf
  change ComplexEllipticFDomain (φ t) m ∧ ComplexEllipticEDomain (φ t) m ∧
    HasDerivAt (fun x => G x * complexEllipticF (φ x) m) (ComplexFunctions.sqrt (f t))⁻¹ t ∧
    HasDerivAt (fun x => G x * complexEllipticE (φ x) m) (B t * (ComplexFunctions.sqrt (f t))⁻¹) t
  have ρ0 : ρ ≠ 0 := by rintro rfl; norm_num at hρ
  have hw0 := Complex.slitPlane_ne_zero hW
  have D0 : D t ≠ 0 := fun h => hw0 (by simp [W, h])
  have hn (x : ℂ) (hx : W x ≠ 0) : 1 + u x ≠ 0 := fun h => hx (by simp [W, h])
  have tx0 : t ≠ 0 := fun h => hw0 (by simp [W, u, h])
  have hs := sqrt_ne_zero_of_mem_slitPlane hW
  have hq := sqrt_ne_zero_of_mem_slitPlane hB
  have hr := sqrt_ne_zero_of_mem_slitPlane hf
  have dU := (((hasDerivAt_id' t).fun_pow 2).const_mul k).congr_deriv (show k * (2 * t ^ 1 * 1) = 2 * k * t by ring)
  have dD := (dU.const_mul (1 + ρ)).const_add 1
  have dY : HasDerivAt y (-(4 * ρ * k * t) / D t ^ 2) t := by
    refine (((dU.const_mul (1 - ρ)).const_add 1).div dD D0).congr_deriv ?_
    dsimp only [D, u]; ring
  have hY : 1 - y t ^ 2 = W t := by
    change 1 - ((1 + (1 - ρ) * u t) / D t) ^ 2 = _
    dsimp only [W]
    rw [div_pow]
    field_simp [D0]
    dsimp only [D]; ring
  have hφ : HasDerivAt φ ((ComplexFunctions.sqrt (W t))⁻¹ * (4 * ρ * k * t / D t ^ 2)) t := by
    have hC : 1 - y t ^ 2 ∈ Complex.slitPlane := hY ▸ hW
    have hd := (SymbolicDerivative.FnC.hasStrictDerivAt_arcsin hC).hasDerivAt.const_sub ((Real.pi : ℂ) / 2)
    refine (hd.comp t dY).congr_deriv ?_
    rw [hY]; ring
  have hsin : Complex.sin (φ t) ^ 2 = W t := by
    rw [show Complex.sin (φ t) ^ 2 = 1 - Complex.cos (φ t) ^ 2 by linear_combination Complex.sin_sq_add_cos_sq (φ t)]
    rw [show Complex.cos (φ t) = y t from cos_arccos_complex _, hY]
  have hker : 1 - m * Complex.sin (φ t) ^ 2 = B t := by
    rw [hsin]
    change 1 - m * (4 * ρ * u t * (1 + u t) / D t ^ 2) = (1 - u t + u t ^ 2) / D t ^ 2
    field_simp [D0]
    dsimp only [D, m]; ring_nf; rw [hρ]; ring
  have hm : m ≠ 1 := by
    intro h
    have he : ρ = 2 := by change (2 + ρ) / 4 = 1 at h; linear_combination 4 * h
    rw [he] at hρ; norm_num at hρ
  have hED : ComplexEllipticEDomain (φ t) m := by unfold ComplexEllipticEDomain; exact hker ▸ hB
  have hFD : ComplexEllipticFDomain (φ t) m := ⟨hker ▸ hB, fun h => (hm h).elim⟩
  have dc : DifferentiableAt ℂ D t := dD.differentiableAt
  have dc2 := (dc.fun_pow 2)
  have ud : DifferentiableAt ℂ u t := dU.differentiableAt
  have dW : DifferentiableAt ℂ W t := ((ud.const_mul _).fun_mul (ud.const_add _)).fun_div dc2 (pow_ne_zero _ D0)
  have dB : DifferentiableAt ℂ B t := ((ud.const_sub _).fun_add (ud.fun_pow 2)).fun_div dc2 (pow_ne_zero _ D0)
  have df : DifferentiableAt ℂ f t := ((ud.fun_pow 3).const_add _).const_mul _
  have dG : DifferentiableAt ℂ G t := ((differentiableAt_id.fun_mul (ud.const_add 1)).fun_mul
    (complex_sqrt_differentiable hB dB)).fun_div
      ((complex_sqrt_differentiable hf df).fun_mul (complex_sqrt_differentiable hW dW)) (mul_ne_zero hr hs)
  have hg0 : G t ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero tx0 (hn t hw0)) hq) (mul_ne_zero hr hs)
  have hloc : ∀ᶠ x in 𝓝 t, G x ^ 2 = (4 * a * ρ * k)⁻¹ := by
    filter_upwards [dc.continuousAt.eventually_ne D0, dW.continuousAt.eventually_ne hw0, dB.continuousAt.eventually_ne (Complex.slitPlane_ne_zero hB)] with x hx hw hb
    have hx2 : x ≠ 0 := fun h => hw (by simp [W, u, h])
    have hu1 := hn x hw
    change (x * (1 + u x) * ComplexFunctions.sqrt (B x) /
      (ComplexFunctions.sqrt (f x) * ComplexFunctions.sqrt (W x))) ^ 2 = _
    simp only [div_pow, mul_pow, SymbolicDerivative.FnC.sqrt_sq]
    have hQ : 1 - u x + u x ^ 2 ≠ 0 := by
      intro h
      exact hb (by simp [B, h])
    have hC : 1 + u x ^ 3 ≠ 0 := by
      rw [show 1 + u x ^ 3 = (1 + u x) * (1 - u x + u x ^ 2) by ring]
      exact mul_ne_zero hu1 hQ
    dsimp only [B, W, f]
    field_simp [hx, hx2, hu1, hQ, hC, hk, ha, ρ0]
    dsimp only [u]
    field_simp [hx2, hk]
    ring
  have dF := hasDerivAt_mul_of_sq_eventually_const dG hloc hg0 ((hasDerivAt_complexEllipticF hFD).comp t hφ)
  have dE := hasDerivAt_mul_of_sq_eventually_const dG hloc hg0 ((hasDerivAt_complexEllipticE hED).comp t hφ)
  refine ⟨hFD, hED, dF.congr_deriv ?_, dE.congr_deriv ?_⟩
  · rw [hker]
    change (t * (1 + u t) * ComplexFunctions.sqrt (B t) / (ComplexFunctions.sqrt (f t) * ComplexFunctions.sqrt (W t))) *
      ((ComplexFunctions.sqrt (B t))⁻¹ * ((ComplexFunctions.sqrt (W t))⁻¹ * (4 * ρ * k * t / D t ^ 2))) = _
    field_simp [hq, hs, hr, D0]
    rw [SymbolicDerivative.FnC.sqrt_sq]
    dsimp only [W, u]
    field_simp [D0]
  · rw [hker]
    change (t * (1 + u t) * ComplexFunctions.sqrt (B t) / (ComplexFunctions.sqrt (f t) * ComplexFunctions.sqrt (W t))) *
      (ComplexFunctions.sqrt (B t) * ((ComplexFunctions.sqrt (W t))⁻¹ * (4 * ρ * k * t / D t ^ 2))) = _
    field_simp [hs, hr, D0]
    rw [SymbolicDerivative.FnC.sqrt_sq, SymbolicDerivative.FnC.sqrt_sq]
    dsimp only [W, u]
    field_simp [D0]

/-- The same sextic coordinate integrates any quadratic polynomial in `x²` with no `x²`
    term. The coefficients follow by comparing the rational kernels after differentiation. -/
theorem hasDerivAt_elliptic_sextic_weighted_complex {a k ρ c e t : ℂ} (hρ : ρ ^ 2 = 3)
    (hk : k ≠ 0) (ha : a ≠ 0)
    (hW : 4 * ρ * (k * t ^ 2) * (1 + k * t ^ 2) / (1 + (1 + ρ) * (k * t ^ 2)) ^ 2 ∈ Complex.slitPlane)
    (hB : (1 - k * t ^ 2 + (k * t ^ 2) ^ 2) / (1 + (1 + ρ) * (k * t ^ 2)) ^ 2 ∈ Complex.slitPlane)
    (hf : a * (1 + (k * t ^ 2) ^ 3) ∈ Complex.slitPlane) :
    let u := fun x : ℂ => k * x ^ 2
    let D := fun x : ℂ => 1 + (1 + ρ) * u x
    let W := fun x : ℂ => 4 * ρ * u x * (1 + u x) / D x ^ 2
    let B := fun x : ℂ => (1 - u x + u x ^ 2) / D x ^ 2
    let φ := fun x : ℂ => ComplexFunctions.arccos ((1 + (1 - ρ) * u x) / D x)
    let m := (2 + ρ) / 4
    let f := fun x : ℂ => a * (1 + (k * x ^ 2) ^ 3)
    let p := fun x : ℂ => a * (1 + (1 + ρ) * (k * x ^ 2))
    let G := fun x : ℂ => x * (1 + u x) * ComplexFunctions.sqrt (B x) /
      (ComplexFunctions.sqrt (f x) * ComplexFunctions.sqrt (W x))
    ComplexEllipticFDomain (φ t) m ∧ ComplexEllipticEDomain (φ t) m ∧
    HasDerivAt (fun x => e * (1 + ρ) / 2 * (x * ComplexFunctions.sqrt (f x) / p x) - e * ρ * (G x * complexEllipticE (φ x) m) +
      (c + e * (ρ - 1) / 2) * (G x * complexEllipticF (φ x) m))
      ((c + e * (k * t ^ 2) ^ 2) / ComplexFunctions.sqrt (f t)) t := by
  dsimp only
  let f : ℂ → ℂ := fun x => a * (1 + (k * x ^ 2) ^ 3)
  let p : ℂ → ℂ := fun x => a * (1 + (1 + ρ) * (k * x ^ 2))
  let w := ComplexFunctions.sqrt (f t)
  let u := k * t ^ 2
  let L := 1 + ρ
  let D := 1 + L * u
  let q := 1 - u + u ^ 2
  obtain ⟨hFD, hED, dF, dE⟩ := hasDerivAt_elliptic_sextic_arccos_complex hρ hk ha hW hB hf
  have D0 : D ≠ 0 := fun h => Complex.slitPlane_ne_zero hW (by change _ / D ^ 2 = _; simp [h])
  have p0 : p t ≠ 0 := mul_ne_zero ha D0
  have w0 : w ≠ 0 := sqrt_ne_zero_of_mem_slitPlane hf
  have hw : w ^ 2 = a * (1 + u ^ 3) := SymbolicDerivative.FnC.sqrt_sq _
  have df : HasDerivAt f (6 * a * k * t * u ^ 2) t := by
    refine ((((((hasDerivAt_id' t).fun_pow 2).const_mul k).fun_pow 3).const_add 1).const_mul a).congr_deriv ?_
    dsimp only [u]; ring
  have dp : HasDerivAt p (2 * a * L * k * t) t := by
    refine (((((hasDerivAt_id' t).fun_pow 2).const_mul k).const_mul L).const_add 1 |>.const_mul a).congr_deriv ?_
    ring
  have dH : HasDerivAt (fun x => x * ComplexFunctions.sqrt (f x) / p x)
      ((D * (1 + 4 * u ^ 3) - 2 * L * u * (1 + u ^ 3)) / D ^ 2 * w⁻¹) t := by
    have ds := df.cpow_const (c := (2 : ℂ)⁻¹) hf
    rw [show (2 : ℂ)⁻¹ - 1 = -(2 : ℂ)⁻¹ by norm_num, Complex.cpow_neg] at ds
    refine (((hasDerivAt_id' t).fun_mul ds).div dp p0).congr_deriv ?_
    change ((1 * w + t * ((2⁻¹ * w⁻¹) * (6 * a * k * t * u ^ 2))) * (a * D) -
      (t * w) * (2 * a * L * k * t)) / (a * D) ^ 2 = _
    field_simp [ha, D0, w0]
    rw [hw]
    dsimp only [D, u]
    ring
  refine ⟨hFD, hED, (((dH.const_mul (e * L / 2)).sub (dE.const_mul (e * ρ))).add
    (dF.const_mul (c + e * (ρ - 1) / 2))).congr_deriv ?_⟩
  change e * L / 2 * ((D * (1 + 4 * u ^ 3) - 2 * L * u * (1 + u ^ 3)) / D ^ 2 * w⁻¹) -
    e * ρ * (q / D ^ 2 * w⁻¹) + (c + e * (ρ - 1) / 2) * w⁻¹ = (c + e * u ^ 2) / w
  field_simp [D0, w0]
  dsimp only [D, L, q]
  ring_nf
  rw [show ρ ^ 3 = ρ * ρ ^ 2 by ring, hρ]
  ring

private theorem eventually_ne_zero_sextic_quadratic {a b k t : ℂ} (ha : a ≠ 0) (hk : k ≠ 0) :
    ∀ᶠ x in 𝓝[≠] t, a + b * (k * x ^ 2) ≠ 0 := by
  have hd : HasDerivAt (fun x => a + b * (k * x ^ 2)) (2 * b * k * t) t := by
    refine ((((hasDerivAt_id' t).fun_pow 2).const_mul k).const_mul b |>.const_add a).congr_deriv ?_
    simp; ring
  refine eventually_ne_zero_of_hasDerivAt hd fun h => ?_
  have hb : b ≠ 0 := fun h0 => ha (by simpa [h0] using h)
  have ht : t ≠ 0 := fun h0 => ha (by simpa [h0] using h)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hb) hk) ht

/-- Neither rational cut radicand is locally constant, including near its isolated poles. -/
theorem sextic_radicands_have_nonzero_derivative_near {k ρ : ℂ} (hρ : ρ ^ 2 = 3) (hk : k ≠ 0) (t : ℂ) :
    let u := fun x : ℂ => k * x ^ 2
    let D := fun x : ℂ => 1 + (1 + ρ) * u x
    ∀ᶠ x in 𝓝[≠] t, D x ≠ 0 ∧
      HasNonzeroDerivativeNear x (fun z => 4 * ρ * u z * (1 + u z) / D z ^ 2) ∧
      HasNonzeroDerivativeNear x (fun z => (1 - u z + u z ^ 2) / D z ^ 2) := by
  let u := fun x : ℂ => k * x ^ 2
  let D := fun x : ℂ => 1 + (1 + ρ) * u x
  let w := fun x : ℂ => 1 + (1 - ρ) * u x
  let b := fun x : ℂ => -(3 + 2 * ρ) + (3 + ρ) * u x
  have ρ0 : ρ ≠ 0 := by rintro rfl; norm_num at hρ
  have hb0 : -(3 + 2 * ρ) ≠ 0 := by
    intro h
    have he : ρ = -(3 / 2) := by linear_combination -(1 / 2 : ℂ) * h
    rw [he] at hρ; norm_num at hρ
  have t0 : ∀ᶠ x : ℂ in 𝓝[≠] t, x ≠ 0 := eventually_ne_zero_of_hasDerivAt (hasDerivAt_id' t) (fun _ => one_ne_zero)
  filter_upwards [eventually_ne_zero_sextic_quadratic (b := 1 + ρ) (a := 1) one_ne_zero hk (t := t),
    eventually_ne_zero_sextic_quadratic (b := 1 - ρ) (a := 1) one_ne_zero hk (t := t),
    eventually_ne_zero_sextic_quadratic (b := 3 + ρ) hb0 hk (t := t), t0] with x hx hw hb hx0
  change D x ≠ 0 at hx
  change w x ≠ 0 at hw
  change b x ≠ 0 at hb
  have hcD : Continuous D := by dsimp [D, u]; fun_prop
  have hcW : Continuous w := by dsimp [w, u]; fun_prop
  have hcB : Continuous b := by dsimp [b, u]; fun_prop
  have hn := hcD.continuousAt.eventually_ne hx
  have hnW := hcW.continuousAt.eventually_ne hw
  have hnB := hcB.continuousAt.eventually_ne hb
  have hnx := continuous_id.continuousAt.eventually_ne hx0
  refine ⟨hx, ⟨fun z => 8 * ρ * k * z * w z / D z ^ 3, ?_⟩,
    ⟨fun z => 2 * k * z * b z / D z ^ 3, ?_⟩⟩
  · filter_upwards [nhdsWithin_le_nhds (hn.and (hnW.and hnx))] with z hz
    have du : HasDerivAt u (2 * k * z) z := by
      refine (((hasDerivAt_id' z).fun_pow 2).const_mul k).congr_deriv ?_
      simp; ring
    have dd := (du.const_mul (1 + ρ)).const_add 1
    refine ⟨((((du.const_mul (4 * ρ)).fun_mul (du.const_add 1))).div (dd.fun_pow 2)
      (pow_ne_zero _ hz.1)).congr_deriv ?_, by
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ρ0) hk) hz.2.2) hz.2.1)
        (pow_ne_zero _ hz.1)⟩
    change (((4 * ρ * (2 * k * z)) * (1 + u z) + (4 * ρ * u z) * (2 * k * z)) * D z ^ 2 -
      (4 * ρ * u z * (1 + u z)) * (2 * D z ^ 1 * ((1 + ρ) * (2 * k * z)))) / (D z ^ 2) ^ 2 = _
    field_simp [hz.1]
    dsimp only [D, w]
    ring
  · filter_upwards [nhdsWithin_le_nhds (hn.and (hnB.and hnx))] with z hz
    have du : HasDerivAt u (2 * k * z) z := by
      refine (((hasDerivAt_id' z).fun_pow 2).const_mul k).congr_deriv ?_
      simp; ring
    have dd := (du.const_mul (1 + ρ)).const_add 1
    refine ⟨(((du.const_sub 1).fun_add (du.fun_pow 2)).div (dd.fun_pow 2)
      (pow_ne_zero _ hz.1)).congr_deriv ?_, by
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hk) hz.2.2) hz.2.1)
        (pow_ne_zero _ hz.1)⟩
    change ((- (2 * k * z) + 2 * u z ^ 1 * (2 * k * z)) * D z ^ 2 -
      (1 - u z + u z ^ 2) * (2 * D z ^ 1 * ((1 + ρ) * (2 * k * z)))) / (D z ^ 2) ^ 2 = _
    field_simp [hz.1]
    dsimp only [D, b]
    ring

def complexSexticK : Expr := .fn "r" (.args [.var "b", .var "a"])
def complexSexticU : Expr := .app2 .mul complexSexticK (.pow (.var "x") (.int 2))
def complexSexticRho : Expr := .app2 .root (.int 3) (.int 2)
def complexSexticD : Expr := .app2 .add (.int 1) (.app2 .mul (.app2 .add (.int 1) complexSexticRho) complexSexticU)
def complexSexticW : Expr := .app2 .mul
  (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) complexSexticRho) complexSexticU) (.app2 .add (.int 1) complexSexticU))
  (.pow (.pow complexSexticD (.int 2)) (.int (-1)))
def complexSexticB : Expr := .app2 .mul
  (.app2 .add (.app2 .sub (.int 1) complexSexticU) (.pow complexSexticU (.int 2)))
  (.pow (.pow complexSexticD (.int 2)) (.int (-1)))
def complexSexticPhi : Expr := .app1 .arccos (.app2 .mul
  (.app2 .add (.int 1) (.app2 .mul (.app2 .sub (.int 1) complexSexticRho) complexSexticU))
  (.pow complexSexticD (.int (-1))))
def complexSexticM : Expr := .app2 .mul (.app2 .add (.int 2) complexSexticRho) (.pow (.int 4) (.int (-1)))
def complexSexticRadicand : Expr := .app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 6)))
def complexSexticG : Expr := .app2 .mul
  (.app2 .mul (.app2 .mul (.var "x") (.app2 .add (.int 1) complexSexticU)) (.app2 .root complexSexticB (.int 2)))
  (.pow (.app2 .mul (.app2 .root complexSexticRadicand (.int 2)) (.app2 .root complexSexticW (.int 2))) (.int (-1)))

def complexSexticConditions : List Condition := [.ne (.var "a") (.int 0), .ne (.var "b") (.int 0),
  .eq (.app2 .mul (.var "a") (.pow complexSexticK (.int 3))) (.var "b")]

theorem complex_sextic_conditions (E : HeadInterpretation ℂ) {env : String → ℂ}
    (hc : ∀ c ∈ complexSexticConditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) env c) :
    let k := E.fn "r" [env "b", env "a"]
    env "a" ≠ 0 ∧ env "b" ≠ 0 ∧ E.fnDefined "r" [env "b", env "a"] ∧
      env "a" * k ^ 3 = env "b" := by
  have K := PowerDerivativeLaws.complexWithHeads E
  have p3 (z : ℂ) : (PowerExtension.complexWithHeads E).pow z 3 = z ^ 3 := by simpa using K.pow_int z 3
  simp [complexSexticConditions, complexSexticK, ConditionHoldsWithPowers, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation,
    p3] at hc
  exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩

/-- The cuts of the inverse cosine and of its elliptic kernel are thin. -/
theorem complex_sextic_cuts_thin (E : HeadInterpretation ℂ) (body : Expr) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" complexSexticConditions body [complexSexticW, complexSexticB] := by
  refine branchCutsAreThin_of_punctured_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hc t => ?_
  obtain ⟨ha, hb, hd, hkb⟩ := complex_sextic_conditions E hc
  let k := E.fn "r" [env "b", env "a"]
  have hk : k ≠ 0 := fun h => hb (by rw [← hkb, show E.fn "r" [env "b", env "a"] = 0 from h]; simp)
  let ρ := ComplexFunctions.sqrt (3 : ℂ)
  have hρ : ρ ^ 2 = 3 := SymbolicDerivative.FnC.sqrt_sq _
  have hrho : (3 : ℂ) ∈ Complex.slitPlane := Or.inl (by norm_num)
  let D := fun x : ℂ => 1 + (1 + ρ) * (k * x ^ 2)
  have hD := sextic_radicands_have_nonzero_derivative_near hρ hk t
  have K := PowerDerivativeLaws.complexWithHeads E
  filter_upwards [hD] with z hz cut hcut
  obtain ⟨hz0, hW, hB⟩ := hz
  change D z ≠ 0 at hz0
  have hD0 := (show Continuous D by dsimp [D]; fun_prop).continuousAt.eventually_ne hz0
  have evalW (x : ℂ) : evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" x) complexSexticW =
      4 * ρ * (k * x ^ 2) * (1 + k * x ^ 2) / D x ^ 2 := by
    simp [complexSexticW, complexSexticD, complexSexticU, complexSexticK, complexSexticRho, evalWithPowers,
      evalArgumentsWithPowers, K.pow_neg_one, K.pow_two, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex, intValue?_two_complex, k, ρ, D, div_eq_mul_inv]
  have evalB (x : ℂ) : evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" x) complexSexticB =
      (1 - k * x ^ 2 + (k * x ^ 2) ^ 2) / D x ^ 2 := by
    simp [complexSexticB, complexSexticD, complexSexticU, complexSexticK, complexSexticRho, evalWithPowers,
      evalArgumentsWithPowers, K.pow_neg_one, K.pow_two, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex, intValue?_two_complex, k, ρ, D, div_eq_mul_inv]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcut
  rcases hcut with rfl | rfl
  all_goals
    refine ⟨hD0.mono (fun x hx => ?_), Or.inl ?_⟩
    · norm_num [complexSexticW, complexSexticB, complexSexticD, complexSexticU, complexSexticK, complexSexticRho,
        DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
        K.pow_neg_one, K.pow_two, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
        intValue?_two_complex, intValue?_neg_one_complex, hrho, hd, D, k, ρ] at hx ⊢
      exact Or.inl hx
    · first | exact hW.congr evalW | exact hB.congr evalB

def sexticArccosSampleHead : HeadInterpretation ℂ :=
  { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }

theorem sexticArccosSampleHead_cuts :
    ∀ e ∈ [complexSexticW, complexSexticB], eval (FieldInterpretation.complex.withHeadInterpretation sexticArccosSampleHead)
      (fun _ => 1) e ∈ Complex.slitPlane := by
  have h3 : 0 < √(3 : ℝ) := by positivity
  have hD : 0 < 2 + √(3 : ℝ) := by positivity
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · norm_num [complexSexticW, complexSexticU, complexSexticD, complexSexticRho, complexSexticK, eval,
      evalArguments, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
      intValue?_two_complex, intValue?_neg_one_complex, sexticArccosSampleHead, complex_sqrt_three]
    norm_cast
    exact Complex.ofReal_mem_slitPlane.mpr (by positivity)
  · norm_num [complexSexticB, complexSexticU, complexSexticD, complexSexticRho, complexSexticK, eval,
      evalArguments, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
      intValue?_two_complex, intValue?_neg_one_complex, sexticArccosSampleHead, complex_sqrt_three]
    norm_cast
    exact Complex.ofReal_mem_slitPlane.mpr (by positivity)

end OSR.Toolkit
