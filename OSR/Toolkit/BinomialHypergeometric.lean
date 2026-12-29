module

public import OSR.HeadSemantics
public import OSR.Toolkit.Hypergeometric2F1
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.Hypergeometric2F1Complex

@[expose] public section
noncomputable section

/-! # Complex binomial-power hypergeometric charts

After the power substitution `X=x^n`, the head's argument is a Möbius
function of `X`. Euler's identity for `X` gives the derivative of the
prefactor, without splitting principal powers across a product.
-/

namespace OSR.Toolkit

open OSR OSR.FractionalPower Filter Topology

/-- A small positive real exponent sends nonzero points into the right half-plane. -/
theorem cpow_re_pos_of_small_order {v n : ℂ} (hv : v ≠ 0) (hi : n.im = 0)
    (hn : 0 < n.re) (hn' : 2 * n.re < 1) : 0 < (v ^ n).re := by
  have hc : ((n.re : ℝ) : ℂ) = n := Complex.ext rfl (by simpa using hi.symm)
  rw [Complex.cpow_def_of_ne_zero hv, Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  rw [← hc, Complex.im_mul_ofReal, Complex.log_im]
  have hπ := Real.pi_pos
  have h1 := Complex.neg_pi_lt_arg v
  have h2 := Complex.arg_le_pi v
  constructor <;> nlinarith [mul_lt_mul_of_pos_right h1 hn, mul_le_mul_of_nonneg_right h2 hn.le,
    mul_lt_mul_of_pos_right hn' hπ]

/-- The Möbius chart for a pair of binomial powers. Its only head cut is at
`c*(a+bX)/(a*(c+dX))` on the nonpositive real axis. -/
theorem one_sub_binomial_pair_argument {a b c d X : ℂ} (ha : a ≠ 0) (hC : c + d * X ≠ 0) :
    1 - (-(b * c - a * d) * X / (a * (c + d * X))) =
      c * (a + b * X) / (a * (c + d * X)) := by
  field_simp
  ring

/-- Common derivative of the printed normalized primitive, before dividing
by `c`. The only requirement on the inner function is Euler's identity
`t * X' = n * X t`; thus the proof works at `t = 0` for literal `X = x²`. -/
theorem hasDerivAt_binomial_pair_hypergeometric2F1 {E : HeadInterpretation ℂ}
    {a b c d p q n t u : ℂ} {X : ℂ → ℂ}
    (ha : a ≠ 0) (hn : n ≠ 0) (hq : n * (p + q + 1) + 1 = 0)
    (hr : ¬IsNonpositiveInteger n⁻¹)
    (hX : HasDerivAt X u t) (hEuler : t * u = n * X t)
    (hA : (PowerExtension.complexWithHeads E).powDefined (a + b * X t) p)
    (hC : (PowerExtension.complexWithHeads E).powDefined (c + d * X t) q)
    (hcut : c * (a + b * X t) / (a * (c + d * X t)) ∈ Complex.slitPlane) :
    let A := fun x => a + b * X x
    let C := fun x => c + d * X x
    let z := fun x => -(b * c - a * d) * X x / (a * C x)
    HasDerivAt (fun x => x * A x ^ p * C x ^ (q + 1) * (1 - z x) ^ (-p) *
      hypergeometric2F1 n⁻¹ (-p) (n⁻¹ + 1) (z x))
      (c * (A t ^ p * C t ^ q)) t := by
  let A := fun x => a + b * X x
  let C := fun x => c + d * X x
  let D := b * c - a * d
  let z := fun x => -D * X x / (a * C x)
  let zd := -D * c * u / (a * C t ^ 2)
  let y := fun x => x * A x ^ p * C x ^ (q + 1)
  let V := A t ^ p * C t ^ q
  let R := n * c * V
  let B := c * A t / (a * C t)
  let K := PowerDerivativeLaws.complexWithHeads E
  have hA0 : A t ≠ 0 := K.ne_zero _ _ hA
  have hC0 : C t ≠ 0 := K.ne_zero _ _ hC
  have hB : B ≠ 0 := Complex.slitPlane_ne_zero hcut
  have eB : 1 - z t = B := one_sub_binomial_pair_argument ha hC0
  have hq' : p + q + 1 = -n⁻¹ := by
    apply (mul_left_cancel₀ hn)
    rw [mul_neg, mul_inv_cancel₀ hn]
    linear_combination hq
  have dA : HasDerivAt A (b * u) t := (hX.const_mul b).const_add a
  have dC : HasDerivAt C (d * u) t := (hX.const_mul d).const_add c
  have dz : HasDerivAt z zd t := by
    refine ((hX.const_mul (-D)).fun_div (dC.const_mul a) (mul_ne_zero ha hC0)).congr_deriv ?_
    dsimp only [z, zd, C]
    field_simp [show c + d * X t ≠ 0 from hC0]
    ring
  have ep : C t ^ (q + 1) = C t ^ q * C t := by rw [Complex.cpow_add _ _ hC0, Complex.cpow_one]
  have ey : y t = t * V * C t := by dsimp only [y, V]; rw [ep]; ring
  have dAp := K.hasDerivAt_comp_div (f := A) (t := t) hA dA
  have dCp := K.hasDerivAt_comp_div (f := C) (t := t) (p := q + 1) (K.defined_of_eq_add_int 1 hC (by simp)) dC
  have hc : c ≠ 0 := by intro hc; exact hB (by simp [B, hc])
  have ez : zd / B = d * u / C t - b * u / A t := by
    dsimp only [zd, B, D]
    field_simp [hA0, hC0, ha, hc]
    dsimp only [A, C]
    ring
  have hcR : n⁻¹ * R = c * V := by dsimp only [R]; field_simp
  have dy : HasDerivAt y (n⁻¹ * R - p * (zd / B) * y t) t := by
    refine (((hasDerivAt_id' t).fun_mul dAp).fun_mul dCp).congr_deriv ?_
    change (1 * A t ^ p + t * (p * A t ^ p * (b * u) / A t)) * C t ^ (q + 1) +
      t * A t ^ p * ((q + 1) * C t ^ (q + 1) * (d * u) / C t) = _
    rw [ep, ey, hcR, ez]
    have hlin : t * u * (p + q + 1) = -X t := by rw [hEuler, hq']; field_simp
    have eC : C t + d * (t * u * (p + q + 1)) = c := by rw [hlin]; dsimp only [C]; ring
    calc
      _ = V * (C t + d * (t * u * (p + q + 1))) +
          p * (b * u / A t - d * u / C t) * (t * V * C t) := by
            dsimp only [V]
            field_simp [hA0, hC0]
            ring
      _ = _ := by rw [eC]; ring
  have rel : y t * zd = R * z t := by
    rw [ey]
    dsimp only [R, zd, z]
    calc
      _ = (t * u) * (-D * c * V / (a * C t)) := by field_simp [hC0]
      _ = _ := by rw [hEuler]; ring
  have hh := hasDerivAt_normalized_mul_hypergeometric2F1_complex (z := z) (y := y) hr
    (eB ▸ hcut) dz (eB.symm ▸ dy) rel
  refine hh.congr_deriv ?_
  exact hcR

/-- The binomial chart is thin wherever the inner function has nonzero
slope. In the quadratic case its only critical point maps to `1-z=1`. -/
theorem frequently_binomial_pair_argument_mem_slitPlane {a b c d t u : ℂ} {X : ℂ → ℂ}
    (ha : a ≠ 0) (hc : c ≠ 0) (hD : b * c - a * d ≠ 0) (hC : c + d * X t ≠ 0)
    (hX : HasDerivAt X u t) (hu : u ≠ 0) :
    ∃ᶠ x in 𝓝 t, c * (a + b * X x) / (a * (c + d * X x)) ∈ Complex.slitPlane := by
  have dA : HasDerivAt (fun x => a + b * X x) (b * u) t := (hX.const_mul b).const_add a
  have dC : HasDerivAt (fun x => c + d * X x) (d * u) t := (hX.const_mul d).const_add c
  have hd := (dA.const_mul c).fun_div (dC.const_mul a) (mul_ne_zero ha hC)
  refine frequently_mem_slitPlane_of_hasDerivAt hd ?_
  have heq : (c * (b * u) * (a * (c + d * X t)) - c * (a + b * X t) * (a * (d * u))) =
      c * a * (b * c - a * d) * u := by ring
  rw [heq]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hc ha) hD) hu)
    (pow_ne_zero _ (mul_ne_zero ha hC))

/-- With integral `p` the powers of the ratio split globally. The head cut
is unnecessary exactly when the series terminates (`p ≥ 0`). -/
theorem hasDerivAt_binomial_pair_integral_hypergeometric2F1 {E : HeadInterpretation ℂ}
    {a b c d q n t u : ℂ} {X : ℂ → ℂ} (p : ℤ)
    (ha : a ≠ 0) (hc : c ≠ 0) (hn : n ≠ 0) (hq : n * ((p : ℂ) + q + 1) + 1 = 0)
    (hr : ¬IsNonpositiveInteger n⁻¹)
    (hX : HasDerivAt X u t) (hEuler : t * u = n * X t)
    (hC : (PowerExtension.complexWithHeads E).powDefined (c + d * X t) q)
    (hcut : c * (a + b * X t) / (a * (c + d * X t)) ∈ Complex.slitPlane ∨ 0 ≤ p) :
    let A := fun x => a + b * X x
    let C := fun x => c + d * X x
    let z := fun x => -(b * c - a * d) * X x / (a * C x)
    HasDerivAt (fun x => (a ^ p / c ^ (p + 1)) *
      (x * C x ^ (-n⁻¹) * hypergeometric2F1 n⁻¹ (-(p : ℂ)) (n⁻¹ + 1) (z x)))
      (A t ^ p * C t ^ q) t := by
  let A := fun x => a + b * X x
  let C := fun x => c + d * X x
  let D := b * c - a * d
  let z := fun x => -D * X x / (a * C x)
  let zd := -D * c * u / (a * C t ^ 2)
  let y := fun x => x * C x ^ (-n⁻¹)
  let V := C t ^ (-n⁻¹ - 1)
  let R := n * c * V
  let B := c * A t / (a * C t)
  let K := PowerDerivativeLaws.complexWithHeads E
  have hC0 : C t ≠ 0 := K.ne_zero _ _ hC
  have eB : 1 - z t = B := one_sub_binomial_pair_argument ha hC0
  have hq' : (p : ℂ) + q + 1 = -n⁻¹ := by
    apply (mul_left_cancel₀ hn)
    rw [mul_neg, mul_inv_cancel₀ hn]
    linear_combination hq
  have dC : HasDerivAt C (d * u) t := (hX.const_mul d).const_add c
  have dz : HasDerivAt z zd t := by
    refine ((hX.const_mul (-D)).fun_div (dC.const_mul a) (mul_ne_zero ha hC0)).congr_deriv ?_
    dsimp only [z, zd, C]
    field_simp [show c + d * X t ≠ 0 from hC0]
    ring
  have ep : C t ^ (-n⁻¹) = V * C t := by
    dsimp only [V]
    calc
      _ = C t ^ (-n⁻¹ - 1) * C t ^ (1 : ℂ) := by rw [← Complex.cpow_add _ _ hC0, sub_add_cancel]
      _ = _ := by rw [Complex.cpow_one]
  have ey : y t = t * V * C t := by dsimp only [y]; rw [ep]; ring
  have hp : (PowerExtension.complexWithHeads E).powDefined (C t) (-n⁻¹) :=
    K.defined_of_eq_add_int (p + 1) hC (by push_cast; linear_combination -hq')
  have dCp := K.hasDerivAt_comp hp dC
  have hcR : n⁻¹ * R = c * V := by dsimp only [R]; field_simp
  have dy : HasDerivAt y (n⁻¹ * R) t := by
    refine ((hasDerivAt_id' t).fun_mul dCp).congr_deriv ?_
    change 1 * C t ^ (-n⁻¹) + t * (-n⁻¹ * V * (d * u)) = _
    rw [ep, hcR]
    have he : t * u * n⁻¹ = X t := by rw [hEuler]; field_simp
    dsimp only [C]
    linear_combination -d * V * he
  have rel : y t * zd = R * z t := by
    rw [ey]
    dsimp only [R, zd, z]
    calc
      _ = (t * u) * (-D * c * V / (a * C t)) := by field_simp [hC0]
      _ = _ := by rw [hEuler]; ring
  have hdom : 1 - z t ∈ Complex.slitPlane ∨ IsNonpositiveInteger (-(p : ℂ)) := by
    rw [eB]
    refine hcut.imp id fun h => ⟨p.toNat, ?_⟩
    have hnat : ((p.toNat : ℕ) : ℂ) = (p : ℂ) := by exact_mod_cast Int.toNat_of_nonneg h
    rw [hnat]
  have hh := hasDerivAt_mul_hypergeometric2F1_complex hr hdom dy dz rel
  refine (hh.const_mul (a ^ p / c ^ (p + 1))).congr_deriv ?_
  rw [hcR, eB, Complex.cpow_intCast]
  have hv : V = C t ^ q * C t ^ p := by
    dsimp only [V]
    rw [← Complex.cpow_intCast, ← Complex.cpow_add _ _ hC0]
    congr 1
    linear_combination -hq'
  rw [hv]
  dsimp only [B]
  rw [div_zpow, mul_zpow, mul_zpow, zpow_add₀ hc, zpow_one]
  field_simp [zpow_ne_zero _ ha, zpow_ne_zero _ hc, zpow_ne_zero _ hC0]
  dsimp only [A, C]
  rw [mul_comm (X t) d]
  exact mul_comm _ _

/-- The variable power in the bilinear binomial chart satisfies Euler's
identity even on the base cut when its exponent is integral. -/
theorem cpow_euler_derivative {E : HeadInterpretation ℂ} {n t : ℂ}
    (h : (PowerExtension.complexWithHeads E).powDefined t n) :
    HasDerivAt (fun x => x ^ n) (n * t ^ n / t) t ∧ t * (n * t ^ n / t) = n * t ^ n := by
  have K := PowerDerivativeLaws.complexWithHeads E
  refine ⟨?_, ?_⟩
  · have hd := K.hasDerivAt_comp_div (f := fun x : ℂ => x) (t := t) h (hasDerivAt_id' t)
    change HasDerivAt (fun x : ℂ => x ^ n) (n * t ^ n * 1 / t) t at hd
    simpa only [mul_one] using hd
  · field_simp [K.ne_zero _ _ h]

end OSR.Toolkit
