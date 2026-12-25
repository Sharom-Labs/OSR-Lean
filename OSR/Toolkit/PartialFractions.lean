module

public import OSR.Toolkit.BinomialExpansion
public import OSR.Toolkit.TwoLinearFactors

@[expose] public section

/-!
# Partial fractions for two linear factors with negative integer exponents

If `v B + u A = D ≠ 0` for constants `u`, `v`, and `D`, and if `p` and `q` are negative integers,
then `A^p B^q` is

* `Σⱼ binomial(j - q - 1, j) u^j v^(-q) D^(q - j) A^(j + p)`, with `j` from 0 to `-p - 1`, plus
* `Σₖ binomial(k - p - 1, k) v^k u^(-p) D^(p - k) B^(k + q)`, with `k` from 0 to `-q - 1`.

For `A = a + b x` and `B = c + d x` this is so with `v = b`, `u = -d`, and `D = b c - a d`.  For
`b x + c x^2 = x (b + c x)` it is so with `A = x`, `B = b + c x`, `v = 1`, `u = -c`, and `D = b`.

* `sum_choose_mul_pow_add_sum_choose_mul_pow`: the identity for `s + t = 1`;
* `inverse_powers_eq_partial_fractions`: the identity for `A^p B^q`;
* `partial_fraction_terms_read`: each of the two sums is defined and has its value;
* `partial_fractions_read`: their sum has the value `A^p B^q`;
* `IsPartialFractions r e A B u v D p q`: the rule `r` has these partial fractions of `e` in its
  integral;
* `holdsFX_…_of_linearPartialFractions`: `r` holds for `e = (a + b x)^p (c + d x)^q`;
* `holdsFX_…_of_quadraticPartialFractions`: `r` holds for `e = (a + b x + c x^2)^p` with `a = 0`.
-/

namespace OSR

/-- `Σⱼ binomial(j - q - 1, j) u^j v^(-q) D^(q - j) A^(j + p)`, with `j` from 0 to `-p - 1`. -/
def Expr.partialFractionTerms (A u v D : Expr) (p q : String) : Expr :=
  .bind ⟨"arith1", "sum"⟩ "k"
    (.cons (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul
      (.head ⟨"combinat1", "binomial"⟩ (.cons (.app2 .add (.app2 .add (.var "k")
        (.app2 .mul (.int (-1)) (.var q))) (.int (-1))) (.cons (.var "k") .nil)))
      (.pow u (.var "k")))
      (.pow v (.app2 .mul (.int (-1)) (.var q))))
      (.pow D (.app2 .add (.var q) (.app2 .mul (.int (-1)) (.var "k")))))
      (.pow A (.app2 .add (.var "k") (.var p)))) .nil)
    (.cons (.int 0) (.cons (.app2 .add (.app2 .mul (.int (-1)) (.var p)) (.int (-1))) .nil))

/-- The partial fractions of `A^p B^q`, where `D` is `v B + u A`. -/
def Expr.partialFractions (A B u v D : Expr) (p q : String) : Expr :=
  .app2 .add (.partialFractionTerms A u v D p q) (.partialFractionTerms B v u D q p)

/-- `b c - a d`, for four names. -/
def Expr.linearDeterminant (a b c d : String) : Expr :=
  .app2 .add (.app2 .mul (.var b) (.var c))
    (.app2 .mul (.app2 .mul (.int (-1)) (.var a)) (.var d))

/-- `a + b x + c x^2`. -/
def Expr.quadratic : Expr :=
  .app2 .add (.linearFactor "a" "b") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))

end OSR

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower OSR.Heads Finset

/-! ### The identity -/

section Identity

variable {K : Type} [Field K]

theorem one_sub_mul_sum_choose_mul_pow (t : K) (m n : ℕ) :
    (1 - t) * ∑ k ∈ range (n + 1), ((m + 1 + k).choose k : K) * t ^ k =
      (∑ k ∈ range (n + 1), ((m + k).choose k : K) * t ^ k) -
        ((m + 1 + n).choose n : K) * t ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : ((m + 1 + (n + 1)).choose (n + 1) : K) =
        ((m + 1 + n).choose n : K) + ((m + (n + 1)).choose (n + 1) : K) := by
      have h₁ : m + 1 + (n + 1) = (m + 1 + n) + 1 := by omega
      have h₂ : m + (n + 1) = m + 1 + n := by omega
      rw [h₁, h₂, Nat.choose_succ_succ]
      push_cast
      rfl
    rw [sum_range_succ, mul_add, ih, sum_range_succ _ (n + 1), h]
    ring

/-- `t^(n+1) Σⱼ binomial(n + j, j) s^j + s^(m+1) Σₖ binomial(m + k, k) t^k = 1` for `s + t = 1`. -/
theorem sum_choose_mul_pow_add_sum_choose_mul_pow {s t : K} (h : s + t = 1) (m n : ℕ) :
    t ^ (n + 1) * ∑ j ∈ range (m + 1), ((n + j).choose j : K) * s ^ j +
      s ^ (m + 1) * ∑ k ∈ range (n + 1), ((m + k).choose k : K) * t ^ k = 1 := by
  obtain rfl : s = 1 - t := eq_sub_of_add_eq h
  induction m with
  | zero =>
    have h₁ : ∀ n : ℕ, (1 - t) * ∑ k ∈ range (n + 1), ((0 + k).choose k : K) * t ^ k =
        1 - t ^ (n + 1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ, mul_add, ih, zero_add, Nat.choose_self]
        push_cast
        ring
    rw [zero_add, pow_one, h₁ n]
    simp
  | succ m ih =>
    have h₁ : ((n + (m + 1)).choose (m + 1) : K) = ((m + 1 + n).choose n : K) := by
      rw [show n + (m + 1) = m + 1 + n by omega, Nat.choose_symm_add]
    have h₂ : (1 - t) ^ (m + 1 + 1) *
        ∑ k ∈ range (n + 1), ((m + 1 + k).choose k : K) * t ^ k =
          (1 - t) ^ (m + 1) * ((∑ k ∈ range (n + 1), ((m + k).choose k : K) * t ^ k) -
            ((m + 1 + n).choose n : K) * t ^ (n + 1)) := by
      rw [← one_sub_mul_sum_choose_mul_pow, pow_succ, mul_assoc]
    rw [sum_range_succ, h₂, h₁]
    linear_combination ih

/-- The partial fractions of `1/(A^(m+1) B^(n+1))` if `v B + u A = D ≠ 0`. -/
theorem inverse_powers_eq_partial_fractions {A B u v D : K} (hA : A ≠ 0) (hB : B ≠ 0) (hD : D ≠ 0)
    (h : v * B + u * A = D) (m n : ℕ) :
    (A ^ (m + 1))⁻¹ * (B ^ (n + 1))⁻¹ =
      (∑ j ∈ range (m + 1), ((n + j).choose j : K) * u ^ j * v ^ (n + 1) *
        (D ^ (n + 1 + j))⁻¹ * (A ^ (m + 1 - j))⁻¹) +
      ∑ k ∈ range (n + 1), ((m + k).choose k : K) * v ^ k * u ^ (m + 1) *
        (D ^ (m + 1 + k))⁻¹ * (B ^ (n + 1 - k))⁻¹ := by
  have hst : u * A / D + v * B / D = 1 := by
    rw [← add_div, add_comm, h, div_self hD]
  have key : ∀ {A B u v : K}, A ≠ 0 → B ≠ 0 → ∀ m n j : ℕ, j ∈ range (m + 1) →
      (v * B / D) ^ (n + 1) * (((n + j).choose j : K) * (u * A / D) ^ j) *
        ((A ^ (m + 1))⁻¹ * (B ^ (n + 1))⁻¹) =
      ((n + j).choose j : K) * u ^ j * v ^ (n + 1) * (D ^ (n + 1 + j))⁻¹ *
        (A ^ (m + 1 - j))⁻¹ := by
    intro A B u v hA hB m n j hj
    have hj' : j ≤ m + 1 := (mem_range.1 hj).le
    have hA' : A ^ j ≠ 0 := pow_ne_zero _ hA
    have hA'' : A ^ (m + 1 - j) ≠ 0 := pow_ne_zero _ hA
    have hB' : B ^ (n + 1) ≠ 0 := pow_ne_zero _ hB
    have hD' : D ^ (n + 1) ≠ 0 := pow_ne_zero _ hD
    have hD'' : D ^ j ≠ 0 := pow_ne_zero _ hD
    have e : A ^ (m + 1) = A ^ (m + 1 - j) * A ^ j := (pow_sub_mul_pow A hj').symm
    rw [e, div_pow, div_pow, mul_pow, mul_pow, pow_add D (n + 1) j]
    generalize A ^ (m + 1 - j) = a₁ at *
    generalize A ^ j = a₂ at *
    generalize B ^ (n + 1) = b₁ at *
    generalize D ^ (n + 1) = d₁ at *
    generalize D ^ j = d₂ at *
    field_simp
  have h₁ := sum_choose_mul_pow_add_sum_choose_mul_pow hst m n
  calc (A ^ (m + 1))⁻¹ * (B ^ (n + 1))⁻¹
      = 1 * ((A ^ (m + 1))⁻¹ * (B ^ (n + 1))⁻¹) := (one_mul _).symm
    _ = _ := by
      rw [← h₁, add_mul, mul_sum, mul_sum, sum_mul, sum_mul]
      refine congrArg₂ (· + ·) (sum_congr rfl fun j hj => key hA hB m n j hj)
        (sum_congr rfl fun k hk => ?_)
      rw [mul_comm (A ^ (m + 1))⁻¹]
      exact key hB hA n m k hk

end Identity

/-! ### The sums, as the statements write them -/

/-- The conditions say that `p` is a negative integer. -/
def negativeIntegerExponent (cs : List Condition) (p : String) : Bool :=
  (cs.any fun c => decide (c = .int (.var p))) &&
    cs.any fun c => decide (c = .gt (.int 0) (.var p))

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem exists_nat_of_negative_integer_exponent (L : PolynomialLawsNearPoint I P) {cs : List Condition}
    {env : String → 𝕜} (hc : ∀ c ∈ cs, ConditionHoldsWithPowers I P env c) {p : String}
    (h : negativeIntegerExponent cs p = true) : ∃ N : ℕ, env p = ((-(N + 1 : ℕ) : ℤ) : 𝕜) := by
  rw [negativeIntegerExponent, Bool.and_eq_true] at h
  obtain ⟨-, n, hn⟩ := hc _ (mem_of_any h.1)
  have hn' : env p = n := (I.toInt?_eq _ _).1 hn
  obtain ⟨-, -, h₁⟩ := hc _ (mem_of_any h.2)
  have h₂ : I.lt (env p) ((0 : ℤ) : 𝕜) := h₁
  rw [hn'] at h₂
  have h₃ := L.lt_intCast n 0 h₂
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n - 1 by omega)
  refine ⟨N, ?_⟩
  rw [hn', show n = -((N + 1 : ℕ) : ℤ) by push_cast; omega]

/-- A power whose exponent is an integer and whose base is not 0, as a sum reads it. -/
theorem pow_int_read {ρ : String → 𝕜} {a e : Expr} (z : ℤ) (he : eval I ρ e = z)
    (hd : Defined I ρ e) (ha : Defined I ρ a) (h₀ : z < 0 → eval I ρ a ≠ 0) :
    Defined I ρ (.pow a e) ∧ eval I ρ (.pow a e) = eval I ρ a ^ z := by
  have h : I.toInt? (eval I ρ e) = some z := by rw [he]; exact I.toInt?_cast z
  exact ⟨⟨ha, hd, z, h, h₀⟩, eval_pow_of_toInt?_eq_some h⟩

/-- **Each of the two sums is defined and has the value that its terms say.** -/
theorem partial_fraction_terms_read [CharZero 𝕜] (K : PowerDerivativeLaws I P)
    (hB : I.ext.GivesMeaning binomial.sym binomialMeaning)
    (hS : I.ext.GivesMeaning finiteSum.sym finiteSumMeaning) {ρ : String → 𝕜} {A u v D : Expr}
    {p q : String} (hp : p ≠ "k") (hq : q ≠ "k")
    (nA : A.hasNumeralPowers "k" = true) (nu : u.hasNumeralPowers "k" = true)
    (nv : v.hasNumeralPowers "k" = true) (nD : D.hasNumeralPowers "k" = true) {M N : ℕ}
    (hM : ρ p = ((-(M + 1 : ℕ) : ℤ) : 𝕜)) (hN : ρ q = ((-(N + 1 : ℕ) : ℤ) : 𝕜))
    (dA : DefinedWithPowers I P ρ A) (du : DefinedWithPowers I P ρ u) (dv : DefinedWithPowers I P ρ v)
    (dD : DefinedWithPowers I P ρ D) (hA : evalWithPowers I P ρ A ≠ 0) (hD : evalWithPowers I P ρ D ≠ 0) :
    DefinedWithPowers I P ρ (.partialFractionTerms A u v D p q) ∧
      evalWithPowers I P ρ (.partialFractionTerms A u v D p q) =
        ∑ j ∈ range (M + 1), ((N + j).choose j : 𝕜) * evalWithPowers I P ρ u ^ j *
          evalWithPowers I P ρ v ^ (N + 1) * (evalWithPowers I P ρ D ^ (N + 1 + j))⁻¹ *
          (evalWithPowers I P ρ A ^ (M + 1 - j))⁻¹ := by
  let top : Expr := .app2 .add (.app2 .add (.var "k") (.app2 .mul (.int (-1)) (.var q)))
    (.int (-1))
  let b : Expr := .app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul
      (.head ⟨"combinat1", "binomial"⟩ (.cons top (.cons (.var "k") .nil)))
      (.pow u (.var "k")))
      (.pow v (.app2 .mul (.int (-1)) (.var q))))
      (.pow D (.app2 .add (.var q) (.app2 .mul (.int (-1)) (.var "k")))))
      (.pow A (.app2 .add (.var "k") (.var p)))
  let f : PartialFunction 𝕜 := ⟨fun w => eval I (Function.update ρ "k" w) b,
    fun w => Defined I (Function.update ρ "k" w) b⟩
  have key : ∀ i < M + 1, f.dom (i : 𝕜) ∧ f.val (i : 𝕜) =
      ((N + i).choose i : 𝕜) * evalWithPowers I P ρ u ^ i * evalWithPowers I P ρ v ^ (N + 1) *
        (evalWithPowers I P ρ D ^ (N + 1 + i))⁻¹ * (evalWithPowers I P ρ A ^ (M + 1 - i))⁻¹ := by
    intro i hi
    have hρ : ∀ y, y ≠ "k" → Function.update ρ "k" (i : 𝕜) y = ρ y :=
      fun y hy => Function.update_of_ne hy _ _
    have hpi : Function.update ρ "k" (i : 𝕜) p = ((-(M + 1 : ℕ) : ℤ) : 𝕜) := (hρ p hp).trans hM
    have hqi : Function.update ρ "k" (i : 𝕜) q = ((-(N + 1 : ℕ) : ℤ) : 𝕜) := (hρ q hq).trans hN
    have hki : Function.update ρ "k" (i : 𝕜) "k" = i := Function.update_self _ _ _
    obtain ⟨A₁, A₂⟩ := eval_of_has_numeral_powers K hρ nA
    obtain ⟨u₁, u₂⟩ := eval_of_has_numeral_powers K hρ nu
    obtain ⟨v₁, v₂⟩ := eval_of_has_numeral_powers K hρ nv
    obtain ⟨D₁, D₂⟩ := eval_of_has_numeral_powers K hρ nD
    have e₀ : eval I (Function.update ρ "k" (i : 𝕜)) top = ((N + i : ℕ) : 𝕜) := by
      simp only [top, eval, hqi, hki]
      push_cast
      ring
    have e₁ : eval I (Function.update ρ "k" (i : 𝕜)) (.app2 .mul (.int (-1)) (.var q)) =
        ((N + 1 : ℕ) : 𝕜) := by
      simp only [eval, hqi]
      push_cast
      ring
    have e₂ : eval I (Function.update ρ "k" (i : 𝕜))
        (.app2 .add (.var q) (.app2 .mul (.int (-1)) (.var "k"))) =
          ((-(N + 1 + i : ℕ) : ℤ) : 𝕜) := by
      simp only [eval, hqi, hki]
      push_cast
      ring
    have e₃ : eval I (Function.update ρ "k" (i : 𝕜)) (.app2 .add (.var "k") (.var p)) =
        ((-(M + 1 - i : ℕ) : ℤ) : 𝕜) := by
      simp only [eval, hpi, hki]
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    obtain ⟨u₃, u₄⟩ := pow_nat_read (I := I) (ρ := Function.update ρ "k" (i : 𝕜)) (e := .var "k") i
      hki trivial (u₂ du)
    obtain ⟨v₃, v₄⟩ := pow_nat_read (I := I) (N + 1) e₁ ⟨trivial, trivial⟩ (v₂ dv)
    obtain ⟨D₃, D₄⟩ := pow_int_read (I := I) _ e₂ ⟨trivial, trivial, trivial⟩ (D₂ dD)
      fun _ => by rw [← D₁]; exact hD
    obtain ⟨A₃, A₄⟩ := pow_int_read (I := I) _ e₃ ⟨trivial, trivial⟩ (A₂ dA)
      fun _ => by rw [← A₁]; exact hA
    have b₁ : I.ext.headDefined binomial.sym
        [eval I (Function.update ρ "k" (i : 𝕜)) top, Function.update ρ "k" (i : 𝕜) "k"] :=
      (hB _).2.2 ⟨⟨N + i, e₀.symm⟩, ⟨i, hki.symm⟩⟩
    have b₂ : I.ext.head binomial.sym [((N + i : ℕ) : 𝕜), (i : 𝕜)] = ((N + i).choose i : 𝕜) := by
      refine (hB _).1.trans ?_
      change ((natValue ((N + i : ℕ) : 𝕜)).choose (natValue (i : 𝕜)) : 𝕜) = _
      rw [Heads.natValue_cast, Heads.natValue_cast]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial, trivial, trivial⟩, trivial⟩, trivial, trivial⟩, b₁⟩, u₃⟩, v₃⟩,
      D₃⟩, A₃⟩, ?_⟩
    change I.ext.head binomial.sym
        [eval I (Function.update ρ "k" (i : 𝕜)) top, Function.update ρ "k" (i : 𝕜) "k"] *
      eval I (Function.update ρ "k" (i : 𝕜)) (.pow u (.var "k")) *
      eval I (Function.update ρ "k" (i : 𝕜)) (.pow v _) *
      eval I (Function.update ρ "k" (i : 𝕜)) (.pow D _) *
      eval I (Function.update ρ "k" (i : 𝕜)) (.pow A _) = _
    rw [u₄, v₄, D₄, A₄, e₀, hki, b₂, ← u₁, ← v₁, ← D₁, ← A₁, zpow_neg, zpow_natCast, zpow_neg,
      zpow_natCast]
  have hMb : evalWithPowers I P ρ (.app2 .add (.app2 .mul (.int (-1)) (.var p)) (.int (-1))) = (M : 𝕜) := by
    simp only [evalWithPowers, hM]
    push_cast
    ring
  have s := finiteSum_head_eq_sum_range hS (f := f) (b := (M : 𝕜)) (M + 1) (by push_cast; ring)
    (fun j => ((N + j).choose j : 𝕜) * evalWithPowers I P ρ u ^ j * evalWithPowers I P ρ v ^ (N + 1) *
      (evalWithPowers I P ρ D ^ (N + 1 + j))⁻¹ * (evalWithPowers I P ρ A ^ (M + 1 - j))⁻¹) key
  have a : evalArgumentsWithPowers I P ρ (.cons (.int 0)
      (.cons (.app2 .add (.app2 .mul (.int (-1)) (.var p)) (.int (-1))) .nil)) = [0, (M : 𝕜)] := by
    simp only [evalArgumentsWithPowers, hMb]
    simp [evalWithPowers]
  refine ⟨⟨⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩,
    ⟨⟨((0 : ℕ) : 𝕜), (key 0 (by omega)).1⟩, trivial⟩, ?_⟩, ?_⟩
  · change I.ext.bindDefined finiteSum.sym [f] (evalArgumentsWithPowers I P ρ (.cons (.int 0)
      (.cons (.app2 .add (.app2 .mul (.int (-1)) (.var p)) (.int (-1))) .nil)))
    rw [a]
    exact s.1
  · change I.ext.bind finiteSum.sym [f.val] (evalArgumentsWithPowers I P ρ (.cons (.int 0)
      (.cons (.app2 .add (.app2 .mul (.int (-1)) (.var p)) (.int (-1))) .nil))) = _
    rw [a, s.2]

/-- **The partial fractions are defined and have the value `A^p B^q`.** -/
theorem partial_fractions_read [CharZero 𝕜] (K : PowerDerivativeLaws I P)
    (hB : I.ext.GivesMeaning binomial.sym binomialMeaning)
    (hS : I.ext.GivesMeaning finiteSum.sym finiteSumMeaning) {ρ : String → 𝕜} {A B u v D : Expr}
    {p q : String} (hp : p ≠ "k") (hq : q ≠ "k")
    (n : ∀ e ∈ [A, B, u, v, D], e.hasNumeralPowers "k" = true) {M N : ℕ}
    (hM : ρ p = ((-(M + 1 : ℕ) : ℤ) : 𝕜)) (hN : ρ q = ((-(N + 1 : ℕ) : ℤ) : 𝕜))
    (d : ∀ e ∈ [A, B, u, v, D], DefinedWithPowers I P ρ e) (hA : evalWithPowers I P ρ A ≠ 0)
    (hB' : evalWithPowers I P ρ B ≠ 0) (hD : evalWithPowers I P ρ D ≠ 0)
    (h : evalWithPowers I P ρ v * evalWithPowers I P ρ B + evalWithPowers I P ρ u * evalWithPowers I P ρ A = evalWithPowers I P ρ D) :
    DefinedWithPowers I P ρ (.partialFractions A B u v D p q) ∧
      evalWithPowers I P ρ (.partialFractions A B u v D p q) =
        (evalWithPowers I P ρ A ^ (M + 1))⁻¹ * (evalWithPowers I P ρ B ^ (N + 1))⁻¹ := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at n d
  obtain ⟨nA, nB, nu, nv, nD⟩ := n
  obtain ⟨dA, dB, du, dv, dD⟩ := d
  obtain ⟨h₁, h₂⟩ := partial_fraction_terms_read K hB hS hp hq nA nu nv nD hM hN dA du dv dD hA hD
  obtain ⟨h₃, h₄⟩ := partial_fraction_terms_read K hB hS hq hp nB nv nu nD hN hM dB dv du dD hB' hD
  refine ⟨⟨h₁, h₃⟩, ?_⟩
  rw [inverse_powers_eq_partial_fractions hA hB' hD h M N, ← h₂, ← h₄]
  rfl

/-! ### Rules -/

section Rules

variable {r : CalculusRule} {A B u v D : Expr} {p q : String}

/-- `A^p` for a negative integer `p`: where it is defined, `A` is not 0. -/
theorem pow_negative_read (K : PowerDerivativeLaws I P) {ρ : String → 𝕜} {M : ℕ}
    (hM : ρ p = ((-(M + 1 : ℕ) : ℤ) : 𝕜)) (hd : DefinedWithPowers I P ρ (.pow A (.var p))) :
    evalWithPowers I P ρ A ≠ 0 ∧ evalWithPowers I P ρ (.pow A (.var p)) = (evalWithPowers I P ρ A ^ (M + 1))⁻¹ := by
  constructor
  · rcases hd.2.2 with ⟨h, -⟩ | h
    · exact absurd h Bool.false_ne_true
    · exact K.ne_zero _ _ h
  · change P.pow (evalWithPowers I P ρ A) (ρ p) = _
    rw [hM, K.pow_int, zpow_neg, zpow_natCast]

/-- The rule `r` is `∫ C e dx = ∫ C S dx`, where `S` is the partial fractions of `A^p B^q`, with
conditions that make `p` and `q` negative integers and `D` different from 0. -/
structure IsPartialFractions (r : CalculusRule) (e A B u v D : Expr) (p q : String) : Prop where
  shape : r.shape = .antiderivRec := by rfl
  x : r.x = "x" := by rfl
  result : r.result = .var "I1" := by rfl
  integrals : r.integrals = [("I1", newIntegrand r)] := by rfl
  expansion : (newIntegrand r).expandedFactor = .partialFractions A B u v D p q := by rfl
  factors : r.body.arccosh_factors_defined_and_hasDerivAt.isPerm
    ((newIntegrand r).cofactors.flatMap Expr.factors ++ e.factors) = true := by decide
  numeralPowers : ([A, B, u, v, D].all fun e => e.hasNumeralPowers "k") = true := by decide
  exponents : (negativeIntegerExponent r.conditions p && negativeIntegerExponent r.conditions q &&
    decide (p ≠ "k" ∧ q ≠ "k" ∧ p ≠ "x" ∧ q ≠ "x")) = true := by decide
  determinant : (r.conditions.any fun c => decide (c = .ne D (.int 0))) = true := by decide
  excluded : r.excluded = [] := by rfl
  offCutReal : r.offCutReal = [] := by rfl
  offCutComplex : r.offCutComplex = [] := by rfl

/-- `D` is `v B + u A`, a constant, and everything has a value. -/
def IsDeterminant (I : FieldInterpretation 𝕜) (P : PowerExtension I) (A B u v D : Expr) : Prop :=
  ∀ (env : String → 𝕜) (t : 𝕜),
    (∀ e ∈ [A, B, u, v, D], DefinedWithPowers I P (Function.update env "x" t) e) ∧
    evalWithPowers I P (Function.update env "x" t) D = evalWithPowers I P env D ∧
    evalWithPowers I P (Function.update env "x" t) v * evalWithPowers I P (Function.update env "x" t) B +
      evalWithPowers I P (Function.update env "x" t) u * evalWithPowers I P (Function.update env "x" t) A =
        evalWithPowers I P (Function.update env "x" t) D

/-- By the conditions `cs`, `e` is `A^p B^q` for negative integers `p` and `q`. -/
def ReadsNegativePowers (I : FieldInterpretation 𝕜) (P : PowerExtension I) (cs : List Condition) (e A B : Expr)
    (p q : String) : Prop :=
  ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → ∀ (t : 𝕜) (M N : ℕ),
    Function.update env "x" t p = ((-(M + 1 : ℕ) : ℤ) : 𝕜) →
    Function.update env "x" t q = ((-(N + 1 : ℕ) : ℤ) : 𝕜) →
    DefinedWithPowers I P (Function.update env "x" t) e →
      evalWithPowers I P (Function.update env "x" t) A ≠ 0 ∧ evalWithPowers I P (Function.update env "x" t) B ≠ 0 ∧
        evalWithPowers I P (Function.update env "x" t) e =
          (evalWithPowers I P (Function.update env "x" t) A ^ (M + 1))⁻¹ *
            (evalWithPowers I P (Function.update env "x" t) B ^ (N + 1))⁻¹

theorem holdsForAllExponentsWithShape_of_partial_fractions [CharZero 𝕜] {e : Expr} (L : PolynomialLawsNearPoint I P)
    (hB : I.ext.GivesMeaning binomial.sym binomialMeaning)
    (hS : I.ext.GivesMeaning finiteSum.sym finiteSumMeaning) (hr : IsPartialFractions r e A B u v D p q)
    (he : ReadsNegativePowers I P r.conditions e A B p q) (hD : IsDeterminant I P A B u v D) :
    r.HoldsAwayFromExcludedPointsWithPowers I P := by
  obtain ⟨hpq, hk⟩ := (Bool.and_eq_true _ _).mp hr.exponents
  obtain ⟨hp, hq⟩ := (Bool.and_eq_true _ _).mp hpq
  obtain ⟨pk, qk, px, qx⟩ := of_decide_eq_true hk
  have h : ReductionHoldsForAllExponents I P "x" r.conditions r.body (.var "I1") [("I1", newIntegrand r)] := by
    refine reductionHoldsForAllExponents_expand_factor (by decide) (e := e) (List.isPerm_iff.1 hr.arccosh_factors_defined_and_hasDerivAt)
      fun env hc t hd => ?_
    obtain ⟨M, hM⟩ := exists_nat_of_negative_integer_exponent L hc hp
    obtain ⟨N, hN⟩ := exists_nat_of_negative_integer_exponent L hc hq
    have hM' := (Function.update_of_ne px t env).trans hM
    have hN' := (Function.update_of_ne qx t env).trans hN
    obtain ⟨d, h₁, h₂⟩ := hD env t
    obtain ⟨a₁, b₁, e₁⟩ := he env hc t M N hM' hN' hd
    have hD₀ : evalWithPowers I P (Function.update env "x" t) D ≠ 0 := by
      rw [h₁]
      have h₃ := (hc _ (mem_of_any hr.determinant)).2.2
      have h₄ : evalWithPowers I P env (.int 0) = 0 := Int.cast_zero
      rwa [h₄] at h₃
    obtain ⟨h₃, h₄⟩ := partial_fractions_read L.pow hB hS pk qk
      (List.all_eq_true.1 hr.numeralPowers) hM' hN' d a₁ b₁ hD₀ h₂
    rw [hr.expansion]
    exact ⟨h₃, h₄.trans e₁.symm⟩
  simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, hr.excluded, CalculusRule.HoldsForIntegrandWithPowers, hr.shape, hr.x, hr.result]
  rw [hr.integrals]
  exact h

theorem holdsForAllExponentsWithHeads_real_of_partial_fractions {e : Expr} (hr : IsPartialFractions r e A B u v D p q)
    (he : ∀ E : HeadInterpretation ℝ, ReadsNegativePowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      r.conditions e A B p q)
    (hD : ∀ E : HeadInterpretation ℝ, IsDeterminant (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) A B u v D) :
    r.HoldsForAllExponentsWithHeads [binomial, finiteSum] .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, binomial, finiteSum], fun E hE => ?_⟩
  rw [hr.offCutReal]
  exact holdsForAllExponentsWithShape_of_partial_fractions (PolynomialLawsNearPoint.realWithHeads E) (hE binomial (by simp) _ rfl)
    (hE finiteSum (by simp) _ rfl) hr (he E) (hD E)

theorem holdsForAllExponentsWithHeads_complex_of_partial_fractions {e : Expr} (hr : IsPartialFractions r e A B u v D p q)
    (he : ∀ E : HeadInterpretation ℂ, ReadsNegativePowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      r.conditions e A B p q)
    (hD : ∀ E : HeadInterpretation ℂ, IsDeterminant (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      A B u v D) : r.HoldsForAllExponentsWithHeads [binomial, finiteSum] .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, binomial, finiteSum], fun E hE => ?_⟩
  rw [hr.offCutComplex]
  exact holdsForAllExponentsWithShape_of_partial_fractions (PolynomialLawsNearPoint.complexWithHeads E) (hE binomial (by simp) _ rfl)
    (hE finiteSum (by simp) _ rfl) hr (he E) (hD E)

/-! ### `(a + b x)^p (c + d x)^q` -/

/-- `b (c + d x) - d (a + b x) = b c - a d`, for any names other than `x`. -/
theorem is_determinant_linear_factors {a b c d : String}
    (hn : a ≠ "x" ∧ b ≠ "x" ∧ c ≠ "x" ∧ d ≠ "x") :
    IsDeterminant I P (.linearFactor a b) (.linearFactor c d)
      (.app2 .mul (.int (-1)) (.var d)) (.var b) (.linearDeterminant a b c d) := by
  obtain ⟨ha, hb, hc, hd⟩ := hn
  intro env t
  refine ⟨fun e he => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;>
      simp [Expr.linearFactor, Expr.linearDeterminant, DefinedWithPowers]
  · simp only [Expr.linearDeterminant, evalWithPowers, Function.update_of_ne ha, Function.update_of_ne hb,
      Function.update_of_ne hc, Function.update_of_ne hd]
  · simp only [Expr.linearFactor, Expr.linearDeterminant, evalWithPowers, Function.update_of_ne ha,
      Function.update_of_ne hb, Function.update_of_ne hc, Function.update_of_ne hd,
      Function.update_self]
    push_cast
    ring

theorem reads_negative_powers_mul (K : PowerDerivativeLaws I P) (cs : List Condition) (A B : Expr) (p q : String) :
    ReadsNegativePowers I P cs (.app2 .mul (.pow A (.var p)) (.pow B (.var q))) A B p q := by
  intro env _ t M N hM hN hd
  obtain ⟨a₁, a₂⟩ := pow_negative_read K hM hd.1
  obtain ⟨b₁, b₂⟩ := pow_negative_read K hN hd.2
  exact ⟨a₁, b₁, congrArg₂ (· * ·) a₂ b₂⟩

/-- The rule `r` has the partial fractions of `(a + b x)^p (c + d x)^q`. -/
abbrev IsLinearPartialFractions (r : CalculusRule) (a b c d p q : String) : Prop :=
  IsPartialFractions r
    (.app2 .mul (.pow (.linearFactor a b) (.var p)) (.pow (.linearFactor c d) (.var q)))
    (.linearFactor a b) (.linearFactor c d) (.app2 .mul (.int (-1)) (.var d)) (.var b)
    (.linearDeterminant a b c d) p q

/-- **`∫ C (a + b x)^p (c + d x)^q dx` in partial fractions over ℝ**, for `b c - a d ≠ 0`. -/
theorem holdsForAllExponentsWithHeads_real_of_linear_partial_fractions (a b c d p q : String)
    (hr : IsLinearPartialFractions r a b c d p q)
    (hn : a ≠ "x" ∧ b ≠ "x" ∧ c ≠ "x" ∧ d ≠ "x") : r.HoldsForAllExponentsWithHeads [binomial, finiteSum] .real :=
  holdsForAllExponentsWithHeads_real_of_partial_fractions hr
    (fun E => reads_negative_powers_mul (PowerDerivativeLaws.realWithHeads E) _ _ _ _ _)
    fun _ => is_determinant_linear_factors hn

/-- **`∫ C (a + b x)^p (c + d x)^q dx` in partial fractions over ℂ**, for `b c - a d ≠ 0`. -/
theorem holdsForAllExponentsWithHeads_complex_of_linear_partial_fractions (a b c d p q : String)
    (hr : IsLinearPartialFractions r a b c d p q)
    (hn : a ≠ "x" ∧ b ≠ "x" ∧ c ≠ "x" ∧ d ≠ "x") : r.HoldsForAllExponentsWithHeads [binomial, finiteSum] .complex :=
  holdsForAllExponentsWithHeads_complex_of_partial_fractions hr
    (fun E => reads_negative_powers_mul (PowerDerivativeLaws.complexWithHeads E) _ _ _ _ _)
    fun _ => is_determinant_linear_factors hn

/-! ### `(a + b x + c x^2)^p` for `a = 0` -/

theorem is_determinant_quadratic : IsDeterminant I P (.var "x") (.linearFactor "b" "c")
    (.app2 .mul (.int (-1)) (.var "c")) (.int 1) (.var "b") := by
  intro env t
  have hb : ("b" : String) ≠ "x" := by decide
  have hc : ("c" : String) ≠ "x" := by decide
  refine ⟨fun e he => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> simp [Expr.linearFactor, DefinedWithPowers]
  · simp only [evalWithPowers, Function.update_of_ne hb]
  · simp only [Expr.linearFactor, evalWithPowers, Function.update_of_ne hb, Function.update_of_ne hc,
      Function.update_self]
    push_cast
    ring

theorem reads_negative_powers_quadratic (K : PowerDerivativeLaws I P) [CharZero 𝕜] {cs : List Condition}
    (hcs : .eq (.var "a") (.int 0) ∈ cs) (p : String) :
    ReadsNegativePowers I P cs (.pow .quadratic_of_affine_substitution (.var p)) (.var "x") (.linearFactor "b" "c")
      p p := by
  intro env hc t M N hM hN hd
  obtain ⟨h₁, h₂⟩ := pow_negative_read K hM hd
  have hMN : M = N := by
    have h := Int.cast_injective (hM.symm.trans hN)
    push_cast at h
    omega
  subst hMN
  have ha : env "a" = 0 := by simpa [evalWithPowers] using (hc _ hcs).2.2
  have h₃ : evalWithPowers I P (Function.update env "x" t) .quadratic_of_affine_substitution =
      evalWithPowers I P (Function.update env "x" t) (.var "x") *
        evalWithPowers I P (Function.update env "x" t) (.linearFactor "b" "c") := by
    have h₄ : P.pow t ((2 : ℤ) : 𝕜) = t ^ (2 : ℤ) := K.pow_int t 2
    simp only [Expr.quadratic, Expr.linearFactor, evalWithPowers, Function.update_self,
      Function.update_of_ne (show ("a" : String) ≠ "x" by decide),
      Function.update_of_ne (show ("b" : String) ≠ "x" by decide),
      Function.update_of_ne (show ("c" : String) ≠ "x" by decide), h₄, ha, zpow_ofNat]
    ring
  rw [h₃] at h₁ h₂
  exact ⟨left_ne_zero_of_mul h₁, right_ne_zero_of_mul h₁, by rw [h₂, mul_pow, mul_inv]⟩

/-- The rule `r` has the partial fractions of `(a + b x + c x^2)^p` for `a = 0`. -/
abbrev IsQuadraticPartialFractions (r : CalculusRule) : Prop :=
  IsPartialFractions r (.pow .quadratic_of_affine_substitution (.var "p")) (.var "x") (.linearFactor "b" "c")
    (.app2 .mul (.int (-1)) (.var "c")) (.int 1) (.var "b") "p" "p"

/-- **`∫ C (a + b x + c x^2)^p dx` in partial fractions over ℝ**, for `a = 0` and `b ≠ 0`. -/
theorem holdsForAllExponentsWithHeads_real_of_quadratic_partial_fractions (hr : IsQuadraticPartialFractions r)
    (ha : (r.conditions.any fun c => decide (c = .eq (.var "a") (.int 0))) = true := by decide) :
    r.HoldsForAllExponentsWithHeads [binomial, finiteSum] .real :=
  holdsForAllExponentsWithHeads_real_of_partial_fractions hr
    (fun E => reads_negative_powers_quadratic (PowerDerivativeLaws.realWithHeads E) (mem_of_any ha) _)
    fun _ => is_determinant_quadratic

/-- **`∫ C (a + b x + c x^2)^p dx` in partial fractions over ℂ**, for `a = 0` and `b ≠ 0`. -/
theorem holdsForAllExponentsWithHeads_complex_of_quadratic_partial_fractions (hr : IsQuadraticPartialFractions r)
    (ha : (r.conditions.any fun c => decide (c = .eq (.var "a") (.int 0))) = true := by decide) :
    r.HoldsForAllExponentsWithHeads [binomial, finiteSum] .complex :=
  holdsForAllExponentsWithHeads_complex_of_partial_fractions hr
    (fun E => reads_negative_powers_quadratic (PowerDerivativeLaws.complexWithHeads E) (mem_of_any ha) _)
    fun _ => is_determinant_quadratic

end Rules

end OSR.Toolkit
