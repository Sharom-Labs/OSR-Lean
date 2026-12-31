module

public import OSR.FractionalPower.Semantics
import OSR.Toolkit.FactorSlope

@[expose] public section

/-! Substitution on the integer lattice `m + 1 = k n`, with a locally constant scale. -/

namespace OSR.RubiExtension.ComposedPowers

open OSR OSR.FractionalPower OSR.Toolkit

variable {K : Type} [NontriviallyNormedField K] [CharZero K]
  {I : FieldInterpretation K} {P : PowerExtension I}

noncomputable def innerBase (P : PowerExtension I) (c d n x : K) : K :=
  c + d * P.pow x n

noncomputable def latticeScale (P : PowerExtension I) (e m n : K) (k : ℤ) (x : K) : K :=
  P.pow (e*x) m * x / P.pow x n ^ k

private theorem scale_deriv (L : InterpretationLaws I P) {e m n t : K} {k : ℤ}
    (hm : m + 1 = (k : K) * n) (hn : P.powDefined t n) (he : P.powDefined (e*t) m) :
    HasDerivAt (latticeScale P e m n k) 0 t := by
  have ht := L.pow.ne_zero _ _ hn
  have h0 := L.pow.ne_zero _ _ he
  have hx : HasLogarithmicDerivativeAt (fun x : K => x) t⁻¹ t :=
    ⟨ht, (hasDerivAt_id' t).congr_deriv (by simp [ht])⟩
  have hb : HasLogarithmicDerivativeAt (fun x => e*x) t⁻¹ t :=
    ⟨h0, ((hasDerivAt_id' t).const_mul e).congr_deriv (by simp [ht, mul_assoc])⟩
  have hs := hx.pow L hn
  have hs' := hs.pow L (L.pow.int_defined _ k hs.1)
  have hs'' : HasLogarithmicDerivativeAt (fun x => P.pow x n ^ k) ((k : K) * (n*t⁻¹)) t := by
    simpa only [L.pow.pow_int] using hs'
  have H := ((hb.pow L he).mul hx).mul hs''.inv
  have hzero : m * t⁻¹ + t⁻¹ + -((k : K) * (n * t⁻¹)) = 0 := by
    linear_combination hm * t⁻¹
  exact (H.hasDerivAt_zero hzero).congr_of_eventuallyEq
    (.of_forall fun x => div_eq_mul_inv _ _)

private theorem pullback (L : InterpretationLaws I P) {e m n a b c d p q t : K} {k : ℤ}
    {V : K → K} {G : K → K} {σ : K} (hd : d ≠ 0) (hn0 : n ≠ 0)
    (hm : m+1 = (k : K)*n) (hn : P.powDefined t n) (he : P.powDefined (e*t) m)
    (hg : HasDerivAt (fun x => G (V x))
      (σ * ((d * P.pow t n) ^ (k-1) * (d * (n * P.pow t n / t))) *
        P.pow (a + b * P.pow (innerBase P c d n t) q) p) t) :
    HasDerivAt (fun x => latticeScale P e m n k x / (n * d^k) * G (V x))
      (σ * (P.pow (e*t) m * P.pow (a + b * P.pow (innerBase P c d n t) q) p)) t := by
  have ht := L.pow.ne_zero _ _ hn
  have hx := L.alg.ne_zero _ _ hn
  refine (((scale_deriv L hm hn he).div_const (n*d^k)).fun_mul hg).congr_deriv ?_
  rw [zero_div, zero_mul, zero_add]
  dsimp only [latticeScale]
  rw [zpow_sub₀ (mul_ne_zero hd hx), mul_zpow, zpow_one]
  field_simp [zpow_ne_zero k hd, zpow_ne_zero k hx]
  <;> ring

def LatticeStatement (P : PowerExtension I) : Prop :=
  ∀ (a b c d e m n p q t : K) (k : ℤ) (G : K → K),
    d ≠ 0 → n ≠ 0 → m+1 = (k : K)*n → P.powDefined t n → P.powDefined (e*t) m →
    P.powDefined (innerBase P c d n t) q →
    P.powDefined (a+b*P.pow (innerBase P c d n t) q) p →
    (k ≥ 1 ∨ innerBase P c d n t ≠ c) →
    HasDerivAt G ((innerBase P c d n t-c)^(k-1) *
      P.pow (a+b*P.pow (innerBase P c d n t) q) p) (innerBase P c d n t) →
    HasDerivAt (fun x => latticeScale P e m n k x / (n*d^k) * G (innerBase P c d n x))
      (P.pow (e*t) m * P.pow (a+b*P.pow (innerBase P c d n t) q) p) t

private theorem lattice_statement (L : InterpretationLaws I P) : LatticeStatement P := by
  intro a b c d e m n p q t k G hd hn0 hm hn he _ _ _ hg
  have hw : HasDerivAt (innerBase P c d n) (d * (n * P.pow t n / t)) t :=
    ((L.pow.hasDerivAt_pow_div hn).const_mul d).const_add c
  have hh := hg.comp t hw
  have heq : innerBase P c d n t - c = d * P.pow t n := by unfold innerBase; ring
  rw [heq] at hh
  have hh' := pullback L (a := a) (b := b) (c := c) (p := p) (q := q)
    hd hn0 hm hn he (σ := 1) (V := innerBase P c d n) (G := G)
    (hh.congr_deriv (by rw [one_mul]; ring))
  simpa using hh'

def InnerPowerStatement (P : PowerExtension I) : Prop :=
  ∀ (a b c d e m n p q t : K) (k j : ℤ) (G : K → K),
    d ≠ 0 → n ≠ 0 → m+1 = (k : K)*n → (j = 1 ∨ j = -1 ∨ j = 2 ∨ j = -2) →
    q * (j : K) = 1 → P.powDefined t n → P.powDefined (e*t) m →
    P.powDefined (innerBase P c d n t) q →
    let U := fun x => P.pow (innerBase P c d n x) q
    P.powDefined (a+b*U t) p → (k ≥ 1 ∨ U t^j ≠ c) →
    HasDerivAt G (U t^(j-1) * (U t^j-c)^(k-1) * P.pow (a+b*U t) p) (U t) →
    HasDerivAt (fun x => latticeScale P e m n k x * (j : K) / (n*d^k) * G (U x))
      (P.pow (e*t) m * P.pow (a+b*U t) p) t

private theorem inner_power_statement (L : InterpretationLaws I P) : InnerPowerStatement P := by
  intro a b c d e m n p q t k j G hd hn0 hm _ hj hn he hq U _ _ hg
  have hw := L.pow.hasDerivAt_binomial_pow_div hn hq
  change HasDerivAt U (q * U t / innerBase P c d n t * (d * (n * P.pow t n / t))) t at hw
  have hu0 := L.alg.ne_zero _ _ hq
  change U t ≠ 0 at hu0
  have hu : U t ^ j = innerBase P c d n t := by
    have h := (L.alg.mul_int _ q j hq).2
    rw [hj, L.pow.pow_one] at h
    exact h.symm
  have hc : U t ^ j - c = d * P.pow t n := by rw [hu]; unfold innerBase; ring
  have hg' := hg.comp t hw
  have hd' : HasDerivAt (fun x => G (U x))
      (q * ((d * P.pow t n) ^ (k-1) * (d * (n * P.pow t n / t))) * P.pow (a + b * U t) p) t := by
    refine hg'.congr_deriv ?_
    rw [hc, zpow_sub₀ hu0, zpow_one, ← hu]
    field_simp [zpow_ne_zero j hu0]
  have hf := pullback L (a := a) (b := b) (c := c) (p := p) (q := q)
    (V := U) (G := G) hd hn0 hm hn he hd'
  refine (hf.mul_const (j : K) |>.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun x => by ring)
  change (q * (_ : K)) * (j : K) = _
  rw [mul_right_comm, hj, one_mul]

theorem lattice_holds_real : LatticeStatement PowerExtension.real := lattice_statement InterpretationLaws.real

theorem lattice_holds_complex : LatticeStatement PowerExtension.complex := lattice_statement InterpretationLaws.complex

theorem inner_power_holds_real : InnerPowerStatement PowerExtension.real := inner_power_statement InterpretationLaws.real

theorem inner_power_holds_complex : InnerPowerStatement PowerExtension.complex := inner_power_statement InterpretationLaws.complex

/-- The polynomial Jacobian is valid even at the origin; there is no quotient scale. -/
def PolynomialLatticeStatement (P : PowerExtension I) : Prop :=
  ∀ (a b c d e p q t : K) (m n k : ℕ) (G : K → K),
    d ≠ 0 → e ≠ 0 → 0 < n → 0 < k → m+1 = k*n →
    let W := fun x : K => c + d*x^n
    P.powDefined (W t) q → P.powDefined (a+b*P.pow (W t) q) p →
    HasDerivAt G ((W t-c)^(k-1) * P.pow (a+b*P.pow (W t) q) p) (W t) →
    HasDerivAt (fun x => e^m / ((n : K)*d^k) * G (W x))
      ((e*t)^m * P.pow (a+b*P.pow (W t) q) p) t

private theorem polynomial_lattice_statement : PolynomialLatticeStatement P := by
  intro a b c d e p q t m n k G hd _ hn hk hm W _ _ hG
  have hn' : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have H : HasDerivAt W (d*((n : K)*t^(n-1))) t :=
    ((hasDerivAt_pow n t).const_mul d).const_add c
  refine (hG.comp t H |>.const_mul (e^m / ((n : K)*d^k))).congr_deriv ?_
  have hW : W t-c = d*t^n := by dsimp [W]; ring
  have hkn : n*(k-1)+n = k*n := by
    calc
      _ = n*((k-1)+1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = _ := by rw [Nat.sub_add_cancel hk, Nat.mul_comm]
  have hkm : n*(k-1)+(n-1) = m := by omega
  have hkd : d ^ (k-1) * d = d^k := by rw [← pow_succ, Nat.sub_add_cancel hk]
  rw [hW, mul_pow, ← pow_mul, mul_pow]
  generalize P.pow (a+b*P.pow (W t) q) p = T
  have hprod : d^(k-1) * t^(n*(k-1)) * T * (d * ((n : K) * t^(n-1))) =
      (n : K) * d^k * t^m * T := by
    calc
      _ = (n : K) * (d^(k-1)*d) * (t^(n*(k-1))*t^(n-1)) * T := by ring
      _ = _ := by rw [hkd, ← pow_add, hkm]
  rw [hprod]
  field_simp [pow_ne_zero k hd]

theorem polynomial_lattice_holds_real : PolynomialLatticeStatement PowerExtension.real :=
  polynomial_lattice_statement

theorem polynomial_lattice_holds_complex : PolynomialLatticeStatement PowerExtension.complex :=
  polynomial_lattice_statement

end OSR.RubiExtension.ComposedPowers
