module

public import OSR.FractionalPower.Toolkit
public import OSR.Heads.PolyLog
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.RubiExtension.Chapter03.Section03_04.RationalLogKernel
import OSR.Toolkit.LogarithmRatios

@[expose] public noncomputable section

/-! # A pole at zero against a powered affine logarithm -/

namespace OSR.RubiExtension.Logarithms

open OSR.FractionalPower

variable {K : Type} [NontriviallyNormedField K] {J : OSR.FieldInterpretation K} {P : PowerExtension J}

def affineLogArg (P : PowerExtension J) (c d e p t : K) : K := c * P.pow (d+e*t) p

def affineLog (P : PowerExtension J) (ℓ : K → K) (a b c d e p t : K) : K :=
  a+b*ℓ (affineLogArg P c d e p t)

theorem affineLog_derivative {a b c d e p x : K}
    (D : PowerDerivativeLaws J P) (ℓ : K → K)
    (hQ : P.powDefined (d+e*x) p) (hA : affineLogArg P c d e p x ≠ 0)
    (hℓ : HasDerivAt ℓ (affineLogArg P c d e p x)⁻¹ (affineLogArg P c d e p x)) :
    HasDerivAt (affineLog P ℓ a b c d e p) (b*p*e/(d+e*x)) x := by
  have h₀ := OSR.Toolkit.log_deriv_linear (a := d) (b := e) (t := x) (D.ne_zero _ _ hQ)
  have h₁ := OSR.Toolkit.log_deriv_const_mul c (OSR.Toolkit.log_deriv_pow D h₀ hQ)
  have h₂ := hℓ.comp x h₁
  apply (h₂.const_mul b |>.const_add a).congr_deriv
  change b*((affineLogArg P c d e p x)⁻¹*(affineLogArg P c d e p x*(p*(e*(d+e*x)⁻¹)))) = _
  rw [← mul_assoc (affineLogArg P c d e p x)⁻¹, inv_mul_cancel₀ hA, one_mul, div_eq_mul_inv]
  ring

/-- A positive real ratio puts the direct real dilogarithm off its cut. -/
theorem affine_log_at_zero_chart_real {e d x : ℝ} (h : 0 < e/d) (hx : 0 < x) : -e*x/d < 1 := by
  rw [show -e*x/d = -(e/d)*x by ring]
  exact (mul_neg_of_neg_of_pos (neg_neg_of_pos h) hx).trans zero_lt_one

/-- The same ratio does not cut the complex direct chart at a regular log coordinate. -/
theorem affine_log_at_zero_chart_complex {e d x : ℂ} (h : ∃ q : ℝ, 0 < q ∧ e/d = q)
    (hx : x ∈ Complex.slitPlane) : -e*x/d ∈ Heads.polyLogPlane := by
  obtain ⟨q,hq,he⟩ := h
  rw [show -e*x/d = -(e/d)*x by ring, he, ← Complex.ofReal_neg]
  rcases hx with hx | hx
  · exact .inr (by simpa [Complex.mul_re] using (mul_neg_of_neg_of_pos (neg_neg_of_pos hq) hx).trans zero_lt_one)
  · exact .inl (by simpa [Complex.mul_im] using mul_ne_zero (neg_ne_zero.2 hq.ne') hx)

/-- The direct dilogarithm with a powered affine logarithm, over ℝ. -/
theorem rubiExtension03_04AffineLogAtZero_holds_real (a b c d e p x : ℝ)
    (hd : d ≠ 0) (he : e ≠ 0) (hx : x ≠ 0) (hz : -e*x/d < 1)
    (hQ : PowerExtension.real.powDefined (d+e*x) p)
    (hA : 0 < affineLogArg PowerExtension.real c d e p x) :
    let L := affineLog PowerExtension.real Real.log a b c d e p
    let z := fun t => -e*t/d
    HasDerivAt (fun t => (L t-b*p*Real.log (1-z t))*Real.log t-b*p*Heads.realPolyLog 2 (z t)) (L x/x) x := by
  dsimp only
  let r := -d/e
  have hr : r ≠ 0 := div_ne_zero (neg_ne_zero.2 hd) he
  have hZ (t : ℝ) : t/r = -e*t/d := by dsimp [r]; field_simp [hd, he]
  have dL := affineLog_derivative (a := a) (b := b) PowerDerivativeLaws.real Real.log hQ hA.ne'
    (Real.hasDerivAt_log hA.ne')
  have dL' := dL.congr_deriv (show b*p*e/(d+e*x) = b*p*1/(id x-r) by
    rw [show id x-r = (d+e*x)/e by dsimp [r]; field_simp [he]; ring]
    rw [div_div_eq_mul_div]; ring)
  have h := real_simple_pole_log_holds_real (T := id) (a := 0) (b := r) (hasDerivAt_id' x)
    (by simpa using hr) (by simpa using hx) dL' (by simpa [hZ] using hz)
  simpa only [id_eq, sub_zero, hZ, Real.log_abs, mul_one] using h

/-- The direct dilogarithm on the complex log coordinate. -/
theorem rubiExtension03_04AffineLogAtZero_holds_complex (a b c d e p x : ℂ)
    (hd : d ≠ 0) (he : e ≠ 0) (hx : x ∈ Complex.slitPlane) (hz : -e*x/d ∈ Heads.polyLogPlane)
    (hQ : PowerExtension.complex.powDefined (d+e*x) p)
    (hA : affineLogArg PowerExtension.complex c d e p x ∈ Complex.slitPlane) :
    let L := affineLog PowerExtension.complex Complex.log a b c d e p
    let z := fun t => -e*t/d
    HasDerivAt (fun t => (L t-b*p*Complex.log (1-z t))*Complex.log t-b*p*Heads.complexPolyLog 2 (z t)) (L x/x) x := by
  dsimp only
  let r := -d/e
  have hr : r ≠ 0 := div_ne_zero (neg_ne_zero.2 hd) he
  have hZ (t : ℂ) : t/r = -e*t/d := by dsimp [r]; field_simp [hd, he]
  have dL := affineLog_derivative (a := a) (b := b) PowerDerivativeLaws.complex Complex.log hQ
    (Complex.slitPlane_ne_zero hA) (Complex.hasDerivAt_log hA)
  have dL' := dL.congr_deriv (show b*p*e/(d+e*x) = b*p*1/(id x-r) by
    rw [show id x-r = (d+e*x)/e by dsimp [r]; field_simp [he]; ring]
    rw [div_div_eq_mul_div]; ring)
  have h := complex_simple_pole_log_holds_complex (T := id) (a := 0) (b := r) (σ := 1) (hasDerivAt_id' x)
    (by simpa using hr) (by simpa using hx) dL' (by simpa [hZ] using hz)
  simpa only [id_eq, sub_zero, hZ, one_mul, mul_one] using h

/-- The released complementary primitive is valid when its written `Log[z]`
is regular. It leaves the principal logarithm of the source intact. -/
theorem released_affine_log_at_zero_real (a b c d e p x : ℝ)
    (hd : d ≠ 0) (he : e ≠ 0) (hx : x ≠ 0)
    (hz : 0 < -e*x/d)
    (hQ : PowerExtension.real.powDefined (d+e*x) p)
    (hA : 0 < affineLogArg PowerExtension.real c d e p x) :
    let L := affineLog PowerExtension.real Real.log a b c d e p
    let z := fun t => -e*t/d
    HasDerivAt (fun t => L t*Real.log (z t)+b*p*Heads.realPolyLog 2 (1-z t)) (L x/x) x := by
  dsimp only
  let L := affineLog PowerExtension.real Real.log a b c d e p
  let z := fun t => -e*t/d
  have hq := PowerDerivativeLaws.real.ne_zero _ _ hQ
  have hden : 1-z x = (d+e*x)/d := by dsimp [z]; field_simp; ring
  have hw₀ : 1-z x ≠ 0 := hden ▸ div_ne_zero hq hd
  have hw : 1-z x < 1 := by linarith only [hz]
  have dz : HasDerivAt z (-e/d) x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul (-e)).div_const d
  have dL : HasDerivAt L (b*p*e/(d+e*x)) x :=
    affineLog_derivative PowerDerivativeLaws.real Real.log hQ hA.ne' (Real.hasDerivAt_log hA.ne')
  have dlog : HasDerivAt (fun t => Real.log (z t)) x⁻¹ x := by
    apply ((Real.hasDerivAt_log hz.ne').comp x dz).congr_deriv
    change ((-e*x/d)⁻¹)*(-e/d) = x⁻¹
    field_simp
  have dP := (Heads.hasDerivAt_realPolyLog 2 hw hw₀).comp x (dz.const_sub 1)
  rw [show (2 : ℝ)-1 = 1 by norm_num, Heads.realPolyLog_one hw, sub_sub_cancel] at dP
  apply ((dL.mul dlog).add (dP.const_mul (b*p))).congr_deriv
  dsimp only [L, z, Function.comp_apply] at *
  rw [hden]
  field_simp [hq, hx, hd]
  ring

/-- The released complementary primitive is valid when its written `Log[z]`
is regular. It leaves the principal logarithm of the source intact. -/
theorem released_affine_log_at_zero_complex (a b c d e p x : ℂ)
    (hd : d ≠ 0) (he : e ≠ 0) (hx : x ≠ 0)
    (hz : -e*x/d ∈ Complex.slitPlane)
    (hQ : PowerExtension.complex.powDefined (d+e*x) p)
    (hA : affineLogArg PowerExtension.complex c d e p x ∈ Complex.slitPlane) :
    let L := affineLog PowerExtension.complex Complex.log a b c d e p
    let z := fun t => -e*t/d
    HasDerivAt (fun t => L t*Complex.log (z t)+b*p*Heads.complexPolyLog 2 (1-z t)) (L x/x) x := by
  dsimp only
  let L := affineLog PowerExtension.complex Complex.log a b c d e p
  let z := fun t => -e*t/d
  have hq := PowerDerivativeLaws.complex.ne_zero _ _ hQ
  have hden : 1-z x = (d+e*x)/d := by dsimp [z]; field_simp; ring
  have hw₀ : 1-z x ≠ 0 := hden ▸ div_ne_zero hq hd
  have hw : 1-z x ∈ Heads.polyLogPlane := by
    rcases hz with h | h
    · exact .inr (by simpa [z, Complex.sub_re] using sub_lt_self (1 : ℝ) h)
    · exact .inl (by simpa [z, Complex.sub_im] using h)
  have dz : HasDerivAt z (-e/d) x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul (-e)).div_const d
  have dL : HasDerivAt L (b*p*e/(d+e*x)) x :=
    affineLog_derivative PowerDerivativeLaws.complex Complex.log hQ (Complex.slitPlane_ne_zero hA) (Complex.hasDerivAt_log hA)
  have dlog : HasDerivAt (fun t => Complex.log (z t)) x⁻¹ x := by
    apply ((Complex.hasDerivAt_log hz).comp x dz).congr_deriv
    change ((-e*x/d)⁻¹)*(-e/d) = x⁻¹
    field_simp
  have dP := (Heads.hasDerivAt_complexPolyLog 2 hw hw₀).comp x (dz.const_sub 1)
  rw [show (2 : ℂ)-1 = 1 by norm_num, Heads.complexPolyLog_one hw, sub_sub_cancel] at dP
  apply ((dL.mul dlog).add (dP.const_mul (b*p))).congr_deriv
  dsimp only [L, z, Function.comp_apply] at *
  rw [hden]
  field_simp [hq, hx, hd]
  ring

/-- The direct affine terminal on a written open result guard, usable for
complex slopes as well as for the positive-real-ratio rule. -/
def AffineAtZeroConditionalStatement : Prop :=
  ∀ (a b c d e p x : ℂ), d ≠ 0 → e ≠ 0 →
    PowerExtension.complex.powDefined (d+e*x) p →
    affineLogArg PowerExtension.complex c d e p x ∈ Complex.slitPlane →
    x ∈ Complex.slitPlane → 1-(-e*x/d) ∈ Complex.slitPlane →
    let L := affineLog PowerExtension.complex Complex.log a b c d e p
    let z := fun t => -e*t/d
    HasDerivAt (fun t => (L t-b*p*Complex.log (1-z t))*Complex.log t-
      b*p*Heads.complexPolyLog 2 (z t)) (L x/x) x

theorem rubi_extension03_04_affine_log_at_zero_direct_chart_holds_complex :
    AffineAtZeroConditionalStatement := by
  intro a b c d e p x hd he hQ hA hx hz
  have hpoly : -e*x/d ∈ Heads.polyLogPlane := by
    rcases hz with h | h
    · exact .inr (by simpa only [Complex.sub_re, Complex.one_re, sub_pos] using h)
    · exact .inl (by simpa only [Complex.sub_im, Complex.one_im, zero_sub, neg_ne_zero] using h)
  exact rubiExtension03_04AffineLogAtZero_holds_complex a b c d e p x hd he hx hpoly hQ hA

/-- The released chart and the new direct result jointly cover the regular
complex affine terminal on the principal inverse-cube-root coordinate. -/
theorem affine_at_zero_conditional_chart_cover {d e x : ℂ}
    (hx : x ∈ Complex.slitPlane) :
    -e*x/d ∈ Complex.slitPlane ∨ (x ∈ Complex.slitPlane ∧ 1-(-e*x/d) ∈ Complex.slitPlane) := by
  by_cases hz : -e*x/d ∈ Complex.slitPlane
  · exact .inl hz
  · have hn : ¬ 0 < (-e*x/d).re := fun hp => hz (.inl hp)
    exact .inr ⟨hx, .inl (by rw [Complex.sub_re, Complex.one_re]; linarith)⟩

end OSR.RubiExtension.Logarithms
