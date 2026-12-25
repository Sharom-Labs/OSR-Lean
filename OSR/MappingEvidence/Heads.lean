module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import OSR.Heads.Binomial
public import OSR.Heads.BinomialSum
public import OSR.Heads.Identity
public import OSR.Heads.MultipleAngleSums
public import OSR.Heads.Rewrites
public import OSR.Heads.DomainConditions
public import OSR.Heads.GCD
public import OSR.Heads.IntegerPart
public import OSR.Heads.Polynomial
public import OSR.Heads.Rational

@[expose] public section

/-!
# The head symbols: the properties of their meanings

Obligations of the settled heads (`OSRExport/SettledHeads.lean`) that are not already in the head's own
module or in Mathlib.  No rule imports this module.
-/

namespace OSR.MappingEvidence

open OSR.Heads Polynomial MeasureTheory Filter Topology

variable {α : Type} [Field α] [CharZero α]

/-- `hypergeo0#gamma` over ℂ: Euler's integral (DLMF 5.2.1). -/
theorem complex_gamma_eq_integral {z : ℂ} (h : 0 < z.re) :
    Complex.Gamma z = ∫ t in Set.Ioi (0 : ℝ), ((-t).exp : ℂ) * (t : ℂ) ^ (z - 1) :=
  Complex.Gamma_eq_integral h

/-- `hypergeo0#gamma` over ℝ. -/
theorem real_gamma_eq_integral {x : ℝ} (h : 0 < x) :
    Real.Gamma x = ∫ t in Set.Ioi (0 : ℝ), (-t).exp * t ^ (x - 1) :=
  Real.Gamma_eq_integral h

/-- `nums1#gamma`: the limit of `1 + 1/2 + … + 1/n - log n`. -/
theorem tendsto_harmonic_sub_log_eulerMascheroniConstant : Tendsto (fun n : ℕ => ((harmonic n : ℚ) : ℝ) - Real.log n) atTop
    (𝓝 Real.eulerMascheroniConstant) :=
  Real.tendsto_harmonic_sub_log

/-- `combinat1#binomial`: `n! / (m! (n - m)!)`. -/
theorem choose_natValue_eq_factorial_div {n m : ℕ} (h : m ≤ n) :
    ((natValue (n : α)).choose (natValue (m : α)) : α) = n.factorial / (m.factorial * (n - m).factorial) := by
  have h1 : (n.choose m * m.factorial * (n - m).factorial : α) = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  have h2 : ∀ k : ℕ, (k.factorial : α) ≠ 0 := fun k => Nat.cast_ne_zero.2 k.factorial_ne_zero
  rw [natValue_cast, natValue_cast, eq_div_iff (mul_ne_zero (h2 _) (h2 _)), ← h1, mul_assoc]

/-- `osr1#binomial_sum`: the sum over `k` from `0` to `n` of `binomial(n, k) u^(n - k) w^k`. -/
theorem binomialSumValue_natCast_eq_choose_sum (u w : α) (n : ℕ) :
    binomialSumValue u w (n : α) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : α) * u ^ (n - k) * w ^ k := by
  rw [binomialSumValue, natValue_cast]

/-- `osr1#multiple_angle_sum`: the sum over `j` from `0` to `n` and `k` from `0` to `j` of
`binomial(n, j) binomial(j, k) a^(n - j) b^j 2^(-j) cos((j - 2 k) z)`. -/
theorem multipleAngleSumValue_natCast_eq_double_sum (cos : α → α) (a b z : α) (n : ℕ) :
    multipleAngleSumValue cos a b z (n : α) =
      ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (j + 1), (n.choose j : α) * (j.choose k : α) *
        a ^ (n - j) * b ^ j * (2 ^ j)⁻¹ * cos (((j : α) - 2 * k) * z) := by
  rw [multipleAngleSumValue, natValue_cast]

/-- `osr1#multiple_angle_product_sum`: the sum over `j` from `0` to `m` and `k` from `0` to `n` of
`binomial(m, j) binomial(n, k) 2^(-m - n) cos((m - 2 j) y + (n - 2 k) z)`. -/
theorem multipleAngleProductSumValue_natCast_eq_double_sum (cos : α → α) (y z : α) (m n : ℕ) :
    multipleAngleProductSumValue cos y (m : α) z (n : α) =
      ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (n + 1), (m.choose j : α) *
        (n.choose k : α) * (2 ^ (m + n))⁻¹ *
          cos (((m : α) - 2 * j) * y + ((n : α) - 2 * k) * z) := by
  rw [multipleAngleProductSumValue, natValue_cast, natValue_cast]

/-- `arith1#gcd`: it divides both numbers, every common divisor divides it, and it is positive unless
both numbers are `0`; then it is `0`. -/
theorem gcd_intValue_is_greatest_common_divisor (m n : ℤ) : ∃ g : ℕ, (Int.gcd (intValue (m : α)) (intValue (n : α)) : α) = g ∧
    (g : ℤ) ∣ m ∧ (g : ℤ) ∣ n ∧ (∀ d : ℤ, d ∣ m → d ∣ n → d ∣ g) ∧ (g = 0 ↔ m = 0 ∧ n = 0) :=
  ⟨Int.gcd m n, by simp, Int.gcd_dvd_left .., Int.gcd_dvd_right .., fun _ => Int.dvd_coe_gcd,
    Int.gcd_eq_zero_iff⟩

/-- `Numerator` and `Denominator` are those of the value in lowest terms: `v = p/q` with `q > 0` and `p`
and `q` coprime determines both. -/
theorem rat_value_div_eq_of_coprime (p : ℤ) {q : ℕ} (hq : q ≠ 0) (h : p.natAbs.Coprime q) :
    ratValue? ((p : α) / q) = some ⟨p, q, hq, h⟩ := by
  rw [← ratValue?_cast (α := α) ⟨p, q, hq, h⟩, Rat.cast_def]

/-- A polynomial function is the sum of its coefficients times powers, up to the degree. -/
theorem polynomial_function_eq_sum_coeff_mul_pow {f : α → α} (h : HasPolynomialValues f) (v : α) :
    f v = ∑ k ∈ Finset.range ((polynomialOfFunction f).natDegree + 1), (polynomialOfFunction f).coeff k * v ^ k := by
  have : Infinite α := Infinite.of_injective ((↑) : ℕ → α) Nat.cast_injective
  obtain ⟨p, hp⟩ := h
  rw [polynomialOfFunction_eq hp, hp v, Polynomial.eval_eq_sum_range]

omit [CharZero α] in
/-- The degree is the largest exponent with a coefficient that is not `0`. -/
theorem coeff_natDegree_ne_zero_and_coeff_above_eq_zero {f : α → α} (h : polynomialOfFunction f ≠ 0) :
    (polynomialOfFunction f).coeff (polynomialOfFunction f).natDegree ≠ 0 ∧
      ∀ k, (polynomialOfFunction f).natDegree < k → (polynomialOfFunction f).coeff k = 0 :=
  ⟨by simpa using h, fun _ hk => Polynomial.coeff_eq_zero_of_natDegree_lt hk⟩

/-- `P = Q * PolynomialQuotient[P, Q] + PolynomialRemainder[P, Q]`. -/
theorem polynomial_function_eq_mul_quotient_add_remainder {f g : α → α} (hf : HasPolynomialValues f) (hg : HasPolynomialValues g) (v : α) :
    f v = g v * (polynomialOfFunction f / polynomialOfFunction g).eval v + (polynomialOfFunction f % polynomialOfFunction g).eval v := by
  have : Infinite α := Infinite.of_injective ((↑) : ℕ → α) Nat.cast_injective
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  rw [polynomialOfFunction_eq hp, polynomialOfFunction_eq hq, hp v, hq v, ← Polynomial.eval_mul, ← Polynomial.eval_add,
    EuclideanDomain.div_add_mod]

omit [CharZero α] in
/-- The remainder has a smaller degree than the divisor. -/
theorem degree_polynomial_remainder_lt {f g : α → α} (h : polynomialOfFunction g ≠ 0) :
    (polynomialOfFunction f % polynomialOfFunction g).degree < (polynomialOfFunction g).degree :=
  Polynomial.degree_mod_lt _ h

/-- `IntPart` rounds toward `0`: `v - IntPart[v]` has the sign of `v` and is smaller than `1`. -/
theorem abs_sub_intPart_lt_one_and_same_sign (v : ℝ) : |v - intPart v| < 1 ∧ 0 ≤ v * (v - intPart v) := by
  unfold intPart
  split_ifs with h
  · have h1 := Int.floor_le v
    have h2 := Int.lt_floor_add_one v
    exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, mul_nonneg h (by linarith)⟩
  · have h1 := Int.le_ceil v
    have h2 := Int.ceil_lt_add_one v
    exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)⟩

/-- `osr1#nonconstant` can be satisfied: `x` is constant near no point. -/
theorem not_eventually_eq_self (𝕜 : Type) [RCLike 𝕜] (t : 𝕜) : ¬∀ᶠ v in 𝓝 t, v = t := fun h => by
  obtain ⟨v, h1, h2⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : {t}ᶜ ∈ 𝓝[≠] t)).exists
  exact h2 h1

/-- What a predicate of functions of `x` says. -/
def HeadPredicateHolds {𝕜 : Type} (m : HeadMeaning 𝕜) (fs : List (PartialFunction 𝕜)) : Prop :=
  match m with
  | .predicate p => p fs []
  | _ => False

/-- `osr1#defined_near[u, y]` holds if `u` is defined everywhere. -/
theorem definedNear_of_defined_everywhere {𝕜 : Type} [RCLike 𝕜] {u : PartialFunction 𝕜} (hu : ∀ t, u.dom t) (y : PartialFunction 𝕜) :
    HeadPredicateHolds definedNearMeaning [u, y] :=
  fun _ _ => .of_forall hu

/-- `osr1#open_domain[u]` implies `osr1#defined_near[u, y]`, also where the derivative of `y` is 0. -/
theorem definedNear_of_openDomain {𝕜 : Type} [RCLike 𝕜] {u : PartialFunction 𝕜} (hu : HeadPredicateHolds openDomainMeaning [u])
    (y : PartialFunction 𝕜) : HeadPredicateHolds definedNearMeaning [u, y] :=
  fun _ h => hu _ h.self_of_nhds.2

/-- `osr1#identity[f, g]` implies `osr1#rewrites[f, g]`. -/
theorem rewrites_of_identity {𝕜 : Type} [RCLike 𝕜] {f g : PartialFunction 𝕜}
    (h : HeadPredicateHolds identicallyEqualMeaning [f, g]) : HeadPredicateHolds rewritesMeaning [f, g] :=
  fun _ _ => .of_forall fun v => (h v).2

end OSR.MappingEvidence
