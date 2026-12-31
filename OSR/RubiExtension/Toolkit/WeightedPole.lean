module

public import OSR.Toolkit.Hypergeometric2F1Calc
import OSR.FractionalPower.WithExt
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-! # A one-pole terminal for symbolic monomial order

The scale of the original monomial stays inside its power. The two useful
arguments of the head are `x²/r` and `r/x²`; neither requires splitting that
source power into a power of the scale and a power of `x`.
-/
namespace OSR.RubiExtension.Toolkit

open OSR OSR.FractionalPower OSR.Toolkit

variable {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}
  {F : K → K → K → K → K} {Off : K → Prop}

/-- The derivative of the symbolic weight with an extra integer monomial. -/
theorem weighted_power_deriv (L : PowerDerivativeLaws I P) {g m x : K} (j : ℤ)
    (h : P.powDefined (g*x) m) :
    HasDerivAt (fun t => t^j * P.pow (g*t) m) ((m+j) * (x^j * P.pow (g*x) m) / x) x := by
  have hgt := L.ne_zero _ _ h
  have hx := right_ne_zero_of_mul hgt
  have hg := left_ne_zero_of_mul hgt
  have hw := L.hasDerivAt_comp_div h (f := fun t => g*t) (by simpa using (hasDerivAt_id x).const_mul g)
  refine ((hasDerivAt_zpow j x (Or.inl hx)).fun_mul hw).congr_deriv ?_
  rw [zpow_sub₀ hx]
  simp only [zpow_one]
  field_simp [hx, hg, hgt]
  ring

/-- Polynomial or zero-pole term left by the rational split. The only
resonance is the integral order `m = -1-2j`; no scale is factored out. -/
theorem weighted_monomial_terminal (L : PowerDerivativeLaws I P) {g m x : K} (j : ℤ)
    (hx : P.powDefined (g*x) m) (hm : m+((2*j+1 : ℤ) : K) ≠ 0) :
    HasDerivAt (fun t => t^(2*j+1 : ℤ) * P.pow (g*t) m / (m+((2*j+1 : ℤ) : K)))
      (x^(2*j : ℤ) * P.pow (g*x) m) x := by
  have hx₀ := right_ne_zero_of_mul (L.ne_zero _ _ hx)
  refine ((weighted_power_deriv L (2*j+1) hx).div_const _).congr_deriv ?_
  rw [zpow_add_one₀ hx₀]
  field_simp [hm,hx₀]

/-- Derivative of the single normalized pole, also valid with the reciprocal
argument. The case `j = 1, n = 2` is the direct chart, and `n = −2` with
`j = 1−2*order` gives the reciprocal chart. -/
theorem weighted_power_binomial (L : PowerDerivativeLaws I P)
    (H : Hypergeometric2F1DerivativeLaws I P F Off) {x g m c : K} (j n k : ℤ)
    (hn : (n : K) ≠ 0) (h : P.powDefined (g*x) m)
    (hb : ¬IsNonpositiveInteger ((m+j)/(n : K))) (ho : Off (c*x^n)) :
    HasDerivAt (fun t => t^j * P.pow (g*t) m * F k ((m+j)/(n : K)) (((m+j)/(n : K))+1) (c*t^n) / (m+j))
      (x^(j-1) * P.pow (g*x) m * (1-c*x^n)^(-k)) x := by
  have hx := right_ne_zero_of_mul (L.ne_zero _ _ h)
  have hj : m+j ≠ 0 := by
    intro he
    apply hb
    refine ⟨0, ?_⟩
    simp [he]
  have hy := weighted_power_deriv L j h
  have hz : HasDerivAt (fun t => c*t^n) (((n : K)/x)*(c*x^n)) x := by
    refine ((hasDerivAt_zpow n x (Or.inl hx)).const_mul c).congr_deriv ?_
    rw [zpow_sub₀ hx, zpow_one]
    ring
  have hy' : HasDerivAt (fun t => t^j * P.pow (g*t) m)
      ((m+j)/(n : K)*((n : K)/x)*(x^j * P.pow (g*x) m)) x := by
    refine hy.congr_deriv ?_
    field_simp [hx, hn]
  have hF := H.hasDerivAt_factor_mul (t := x) (z := fun t => c*t^n) (a := (k : K)) (p := ((-k : ℤ) : K)) hb rfl
    (by push_cast; rfl) ho hy' hz
  refine (hF.div_const (m+j)).congr_deriv ?_
  rw [L.pow_int, zpow_sub₀ hx, zpow_one]
  field_simp [hx, hn, hj]

/-- Direct argument `t²/r`. The pole contribution is simply the integer
power of the factor `−r`; it requires no sign condition on `r`. -/
theorem weighted_pole_direct (L : PowerDerivativeLaws I P)
    (H : Hypergeometric2F1DerivativeLaws I P F Off) {x g m r : K} (k : ℤ)
    (hr : r ≠ 0) (h : P.powDefined (g*x) m)
    (hb : ¬IsNonpositiveInteger ((m+1)/2)) (ho : Off (r⁻¹*x^2)) :
    HasDerivAt (fun t => (-r)^(-k) * (t * P.pow (g*t) m *
        F k ((m+1)/2) (((m+1)/2)+1) (r⁻¹*t^2) / (m+1)))
      (P.pow (g*x) m * (x^2-r)^(-k)) x := by
  have hb' : ¬IsNonpositiveInteger ((m+(1 : ℤ))/(2 : ℤ) : K) := by simpa using hb
  have ho' : Off (r⁻¹*x^(2 : ℤ)) := by simpa using ho
  have hd := (weighted_power_binomial L H (g := g) 1 2 k (by norm_num) h hb' ho').const_mul ((-r)^(-k))
  simp only [Int.cast_ofNat, Int.cast_one, zpow_natCast, Nat.cast_ofNat, zpow_one, Int.reduceSub,
    zpow_zero, one_mul] at hd
  have hpow (t : K) : t^(2 : ℤ) = t^(2 : ℕ) := zpow_ofNat t 2
  simp only [hpow] at hd
  refine hd.congr_deriv ?_
  have he : x^2-r = (-r) * (1-r⁻¹*x^2) := by field_simp [hr]; ring
  rw [he, mul_zpow]
  ring

/-- Reciprocal argument `r/t²`. Here the integer pole order shifts the
monomial prefactor before the head is evaluated. -/
theorem weighted_pole_reciprocal (L : PowerDerivativeLaws I P)
    (H : Hypergeometric2F1DerivativeLaws I P F Off) {x g m r : K} (k : ℤ)
    (h : P.powDefined (g*x) m)
    (hb : ¬IsNonpositiveInteger ((m+((1-2*k : ℤ) : K))/(-2))) (ho : Off (r*x^(-2 : ℤ))) :
    let j : ℤ := 1-2*k
    let b : K := (m+j)/(-2)
    HasDerivAt (fun t => t^j * P.pow (g*t) m * F k b (b+1) (r*t^(-2 : ℤ)) / (m+j))
      (P.pow (g*x) m * (x^2-r)^(-k)) x := by
  have hx : x ≠ 0 := right_ne_zero_of_mul (L.ne_zero _ _ h)
  have hb' : ¬IsNonpositiveInteger ((m+((1-2*k : ℤ) : K))/((-2 : ℤ) : K)) := by simpa using hb
  have hd := weighted_power_binomial L H (1-2*k) (-2) k (by norm_num) h hb' ho
  simp only [Int.cast_neg, Int.cast_ofNat] at hd
  refine hd.congr_deriv ?_
  have he : x^2-r = x^2 * (1-r*x^(-2 : ℤ)) := by
    rw [zpow_neg]
    field_simp [hx]
  have hxpow : (x^2)^(-k) = x^(2*(-k)) := by
    rw [zpow_mul]
    rw [zpow_ofNat]
  rw [he, mul_zpow, hxpow, show 1-2*k-1 = 2*(-k) by omega]
  ring

/-- The two arguments cover every nonzero real argument except the pole. -/
theorem weighted_pole_real_charts {z : ℝ} (hz : z ≠ 1) : z < 1 ∨ z⁻¹ < 1 := by
  by_cases h : z < 1
  · exact Or.inl h
  · exact Or.inr (inv_lt_one_of_one_lt₀ (lt_of_le_of_ne (le_of_not_gt h) hz.symm))

/-- The two principal cut tests are complementary off the pole. -/
theorem weighted_pole_complex_charts {z : ℂ} (hz : z ≠ 1) :
    1-z ∈ Complex.slitPlane ∨ 1-z⁻¹ ∈ Complex.slitPlane := by
  by_cases hi : z.im = 0
  · have he : (z.re : ℂ) = z := Complex.ext rfl (by simpa using hi.symm)
    rw [← he] at hz ⊢
    have h := weighted_pole_real_charts (show z.re ≠ 1 from fun h => hz (by rw [h, Complex.ofReal_one]))
    simpa only [← Complex.ofReal_inv, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.ofReal_mem_slitPlane, sub_pos] using h
  · exact Or.inl (Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using hi)))

/-- Nonintegral monomial order excludes parameter resonance in both
arguments. Integral monomial orders are handled by rational reduction. -/
theorem weighted_pole_nonresonance {m : K} (k : ℤ) (hm : ∀ j : ℤ, m ≠ j) :
    ¬IsNonpositiveInteger ((m+1)/2) ∧
    ¬IsNonpositiveInteger ((m+((1-2*k : ℤ) : K))/(-2)) := by
  constructor
  · rintro ⟨n, hn⟩
    apply hm (-2*(n : ℤ)-1)
    push_cast
    linear_combination 2*hn
  · rintro ⟨n, hn⟩
    apply hm (2*(n : ℤ)-1+2*k)
    push_cast at hn ⊢
    linear_combination -2*hn

/-- A weighted pole primitive using a registered hypergeometric value. -/
def WeightedPolePrimitive (P : PowerExtension I) (F : K → K → K → K → K)
    (Off : K → Prop) (x g m r : K) (k : ℤ) : Prop :=
  let a := (m+1)/2
    let j : ℤ := 1-2*k
    let b := (m+j)/(-2)
    (Hypergeometric2F1Domain Off k a (a+1) (r⁻¹*x^2) ∧
      HasDerivAt (fun t => (-r)^(-k) * (t * P.pow (g*t) m * F k a (a+1) (r⁻¹*t^2)/(m+1)))
        (P.pow (g*x) m * (x^2-r)^(-k)) x) ∨
    (Hypergeometric2F1Domain Off k b (b+1) (r*x^(-2 : ℤ)) ∧
      HasDerivAt (fun t => t^j * P.pow (g*t) m * F k b (b+1) (r*t^(-2 : ℤ))/(m+j))
        (P.pow (g*x) m * (x^2-r)^(-k)) x)

/-- Exact B5 terminal coverage for a single nonzero quadratic pole, once
partial fractions have separated the rational coefficient. The two
alternatives certify the value domain of the head as well as the derivative. -/
theorem weighted_pole_two_chart (L : PowerDerivativeLaws I P)
    (H : Hypergeometric2F1DerivativeLaws I P F Off)
    (covers : ∀ z : K, z ≠ 1 → Off z ∨ Off z⁻¹)
    {x g m r : K} (k : ℤ) (hr : r ≠ 0) (hx : x^2 ≠ r)
    (h : P.powDefined (g*x) m) (hm : ∀ j : ℤ, m ≠ j) :
    WeightedPolePrimitive P F Off x g m r k := by
  obtain ⟨ha,hb⟩ := weighted_pole_nonresonance k hm
  have harg : r⁻¹*x^2 ≠ 1 := by
    intro he
    apply hx
    field_simp [hr] at he
    exact he
  rcases covers _ harg with hdir | hrec
  · exact Or.inl ⟨Or.inl ⟨rfl, ha, Or.inl hdir⟩, weighted_pole_direct L H k hr h ha hdir⟩
  · have hrec' : Off (r*x^(-2 : ℤ)) := by
      simpa only [mul_inv, inv_inv, zpow_neg, zpow_ofNat] using hrec
    exact Or.inr ⟨Or.inl ⟨rfl, hb, Or.inl hrec'⟩, weighted_pole_reciprocal L H k h hb hrec'⟩

/-- Real chart selection with the registered real hypergeometric head. -/
theorem weighted_pole_real (E : HeadInterpretation ℝ)
    (hE : E.Admits HeadSemantics.real [Heads.hypergeometric2F1]) {x g m r : ℝ}
    (k : ℤ) (hr : r ≠ 0) (hx : x^2 ≠ r)
    (h : (PowerExtension.realWithHeads E).powDefined (g*x) m) (hm : ∀ j : ℤ, m ≠ j) :
    WeightedPolePrimitive (PowerExtension.realWithHeads E) realHypergeometric2F1 (· < 1) x g m r k :=
  weighted_pole_two_chart (PowerDerivativeLaws.realWithHeads E)
    (Hypergeometric2F1DerivativeLaws.real (by simp) hE)
    (fun _ hz => weighted_pole_real_charts hz) k hr hx h hm

/-- Complex chart selection with the registered principal hypergeometric head. -/
theorem weighted_pole_complex (E : HeadInterpretation ℂ)
    (hE : E.Admits HeadSemantics.complex [Heads.hypergeometric2F1]) {x g m r : ℂ}
    (k : ℤ) (hr : r ≠ 0) (hx : x^2 ≠ r)
    (h : (PowerExtension.complexWithHeads E).powDefined (g*x) m) (hm : ∀ j : ℤ, m ≠ j) :
    WeightedPolePrimitive (PowerExtension.complexWithHeads E) hypergeometric2F1
      (fun z => 1-z ∈ Complex.slitPlane) x g m r k :=
  weighted_pole_two_chart (PowerDerivativeLaws.complexWithHeads E)
    (Hypergeometric2F1DerivativeLaws.complex (by simp) hE)
    (fun _ hz => weighted_pole_complex_charts hz) k hr hx h hm

end OSR.RubiExtension.Toolkit
