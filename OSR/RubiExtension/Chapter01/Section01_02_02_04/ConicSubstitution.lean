module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import OSR.Toolkit.MathlibImports

@[expose] public section

/-! # Rationalizing a single quadratic radical

The slope at a finite anchor uses the conjugate formula, so the substitution
has no removable quotient at the anchor. A slope at infinity works when a
nonzero square root of the quadratic coefficient is available.
-/
namespace OSR.RubiExtension.Trinomials.Conic

section Field
variable {K : Type*} [Field K] [CharZero K]

def finite (e a b x y : K) : K := e * (x + a) / (y + b)
def finiteInverse (e a b z : K) : K := a + (2 * e * a - 2 * b * z) / (z ^ 2 - e)
def infinity (ρ x y : K) : K := y + ρ * x
def infinityInverse (d ρ z : K) : K := (z - d / z) / (2 * ρ)

omit [CharZero K] in
private theorem finite_line {d e a b x y : K} (ha : b ^ 2 = d + e * a ^ 2)
    (hx : y ^ 2 = d + e * x ^ 2) (h : y + b ≠ 0) :
    y - b = finite e a b x y * (x - a) := by
  unfold finite
  field_simp [h]
  linear_combination hx - ha

omit [CharZero K] in

private theorem finite_slope_product {d e a b x y : K} (ha : b ^ 2 = d + e * a ^ 2)
    (hx : y ^ 2 = d + e * x ^ 2) (h : y + b ≠ 0) :
    (e - finite e a b x y ^ 2) * (y + b) = 2 * e * (y - finite e a b x y * x) := by
  let z := finite e a b x y
  have hz : z * (y + b) = e * (x + a) := div_mul_cancel₀ _ h
  have hy := finite_line ha hx h
  change (e - z ^ 2) * (y + b) = 2 * e * (y - z * x)
  linear_combination -z * hz - e * hy

theorem finite_regular {d e a b x y : K} (hd : d ≠ 0) (he : e ≠ 0)
    (ha : b ^ 2 = d + e * a ^ 2) (hx : y ^ 2 = d + e * x ^ 2) (h : y + b ≠ 0) :
    finite e a b x y ^ 2 ≠ e := by
  let z := finite e a b x y
  intro hz
  have hprod := finite_slope_product ha hx h
  change z ^ 2 = e at hz
  change (e - z ^ 2) * (y + b) = 2 * e * (y - z * x) at hprod
  rw [hz, sub_self, zero_mul, eq_comm, mul_eq_zero, or_iff_right (mul_ne_zero two_ne_zero he)] at hprod
  have hzero : d = 0 := by
    rw [sub_eq_zero.1 hprod, mul_pow, hz] at hx
    linear_combination -hx
  exact hd hzero

theorem finite_inverse {d e a b x y : K} (hd : d ≠ 0) (he : e ≠ 0)
    (ha : b ^ 2 = d + e * a ^ 2) (hx : y ^ 2 = d + e * x ^ 2) (h : y + b ≠ 0) :
    finiteInverse e a b (finite e a b x y) = x := by
  let z := finite e a b x y
  have hz : z * (y + b) = e * (x + a) := div_mul_cancel₀ _ h
  have hy := finite_line ha hx h
  change a + (2 * e * a - 2 * b * z) / (z ^ 2 - e) = x
  have hz0 : z ^ 2 - e ≠ 0 := sub_ne_zero.2 (finite_regular hd he ha hx h)
  change y - b = z * (x - a) at hy
  field_simp [hz0]
  linear_combination -hz + z * hy

omit [CharZero K] in
private theorem infinity_conjugate {d e ρ x y : K} (hρ : ρ ^ 2 = e)
    (hx : y ^ 2 = d + e * x ^ 2) : infinity ρ x y * (y - ρ * x) = d := by
  unfold infinity
  linear_combination hx - x ^ 2 * hρ

omit [CharZero K] in

theorem infinity_regular {d e ρ x y : K} (hd : d ≠ 0) (hρ : ρ ^ 2 = e)
    (hx : y ^ 2 = d + e * x ^ 2) : infinity ρ x y ≠ 0 := by
  intro h
  exact hd (by simpa [h] using (infinity_conjugate hρ hx).symm)

theorem infinity_inverse {d e ρ x y : K} (hd : d ≠ 0) (hρ₀ : ρ ≠ 0)
    (hρ : ρ ^ 2 = e) (hx : y ^ 2 = d + e * x ^ 2) :
    infinityInverse d ρ (infinity ρ x y) = x := by
  have h := infinity_regular hd hρ hx
  have hc := infinity_conjugate hρ hx
  unfold infinityInverse
  have hdiv : d / infinity ρ x y = y - ρ * x := (div_eq_iff h).2 (by rw [mul_comm]; exact hc.symm)
  rw [hdiv]
  unfold infinity
  field_simp [hρ₀]
  ring

end Field

section Calculus
variable {K : Type*} [NontriviallyNormedField K] [CharZero K]

theorem finite_strict_deriv {d e a b x : K} {Y : K → K}
    (ha : b ^ 2 = d + e * a ^ 2) (hx : Y x ^ 2 = d + e * x ^ 2) (h : Y x + b ≠ 0)
    (hy : Y x ≠ 0) (hY : HasStrictDerivAt Y (e * x / Y x) x) :
    HasStrictDerivAt (fun v => finite e a b v (Y v))
      ((e - finite e a b x (Y x) ^ 2) / (2 * Y x)) x := by
  let z := finite e a b x (Y x)
  have hp := finite_slope_product ha hx h
  have h' := (((hasStrictDerivAt_id x).add_const a).const_mul e).fun_div (hY.add_const b) h
  refine h'.congr_deriv ?_
  change (e * 1 * (Y x + b) - e * (x + a) * (e * x / Y x)) / (Y x + b) ^ 2 = _
  have hz' : z * (Y x + b) = e * (x + a) := div_mul_cancel₀ _ h
  change (e - z ^ 2) * (Y x + b) = 2 * e * (Y x - z * x) at hp
  rw [← hz']
  field_simp [h, hy]
  linear_combination -hp

theorem infinity_strict_deriv {e ρ x : K} {Y : K → K} (hρ : ρ ^ 2 = e) (hy : Y x ≠ 0)
    (hY : HasStrictDerivAt Y (e * x / Y x) x) :
    HasStrictDerivAt (fun v => infinity ρ v (Y v)) (ρ * infinity ρ x (Y x) / Y x) x := by
  refine (hY.add ((hasStrictDerivAt_id x).const_mul ρ)).congr_deriv ?_
  change e * x / Y x + ρ * 1 = _
  rw [← hρ]
  unfold infinity
  field_simp [hy]
  ring

end Calculus

end OSR.RubiExtension.Trinomials.Conic
