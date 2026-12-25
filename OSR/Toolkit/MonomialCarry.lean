module

public import OSR.Toolkit.TanCarry
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.SubstitutionRule

@[expose] public section

/-!
# Integrands whose parts are monomials in two functions

Let `y = γ T(φ)` with `T` one of `sin`, `cos`, `tan`, `cot`, `sec`, `csc`.  Every other function of
`φ` is a monomial `c ^ i t ^ j` in `t = T(φ)` and one more function `c` of `φ`, and so are the
factors of the new integrand, up to powers of two constants `a` and `b`.  `Bases` holds these four
numbers, and `N.mon p q i j` is `a ^ p b ^ q c ^ i t ^ j`.

`Mono N p q i j e h` says that `e = h · N.mon p q i j`.  Products add the exponents and integer
powers multiply them.  `Factor N p q i j k` says that a factor `k` of the new integrand has the
value `N.mon p q i j`, and `MonomialQuotientValue.div_factor_right` and `MonomialQuotientValue.div_factor_left` move it into `h`.  What is left at the end
is the constant times the derivative of `y`.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

/-- Two constants and the values of two functions, none of them `0`. -/
structure MonomialBases (𝕜 : Type) [Field 𝕜] where
  a : 𝕜
  b : 𝕜
  c : 𝕜
  t : 𝕜
  a_ne : a ≠ 0
  b_ne : b ≠ 0
  c_ne : c ≠ 0
  t_ne : t ≠ 0

namespace MonomialBases

variable {𝕜 : Type} [Field 𝕜] (N : MonomialBases 𝕜)

/-- `a ^ p b ^ q c ^ i t ^ j`. -/
def monomial (p q i j : ℤ) : 𝕜 := N.a ^ p * N.b ^ q * (N.c ^ i * N.t ^ j)

theorem monomial_ne (p q i j : ℤ) : N.monomial p q i j ≠ 0 :=
  mul_ne_zero (mul_ne_zero (zpow_ne_zero _ N.a_ne) (zpow_ne_zero _ N.b_ne))
    (mul_ne_zero (zpow_ne_zero _ N.c_ne) (zpow_ne_zero _ N.t_ne))

theorem monomial_zero : N.monomial 0 0 0 0 = 1 := by simp [monomial]

theorem monomial_add (p q i j p' q' i' j' : ℤ) :
    N.monomial (p + p') (q + q') (i + i') (j + j') = N.monomial p q i j * N.monomial p' q' i' j' := by
  simp only [monomial, zpow_add₀ N.a_ne, zpow_add₀ N.b_ne, zpow_add₀ N.c_ne, zpow_add₀ N.t_ne]
  ring

theorem monomial_mul (p q i j z : ℤ) :
    N.monomial (p * z) (q * z) (i * z) (j * z) = N.monomial p q i j ^ z := by
  simp only [monomial, mul_zpow, zpow_mul]

theorem eq_monomial_of_exponents {r w : 𝕜} {p q l : ℤ} (h : r = N.a ^ p * N.b ^ q * w) (hw : w = N.c ^ l) :
    r = N.monomial p q l 0 := by
  rw [h, hw, monomial, zpow_zero, mul_one]

/-- A cofactor of `N.a`. -/
theorem mon_of_mul {r s w : 𝕜} {q l : ℤ} (hr : N.a = r) (h : r * s = N.b ^ q * w)
    (hw : w = N.c ^ l) : s = N.monomial (-1) q l 0 := by
  subst hr hw
  rw [monomial, zpow_zero, mul_one, zpow_neg_one, mul_assoc, ← h, inv_mul_cancel_left₀ N.a_ne]

theorem eq_monomial_first_base {r : 𝕜} (hr : N.a = r) : r = N.monomial 1 0 0 0 := by simp [monomial, hr]

end MonomialBases

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} {x n m l : String}
  {φ δe : Expr} {env : String → 𝕜} {A B : String → 𝕜} {t δ v v' w : 𝕜} {N : MonomialBases 𝕜}
  {p q i j p' q' i' j' z : ℤ} {e e' h h' d u : Expr}

variable (I P) in
/-- Where `e` is defined at `A`, `h` is defined at `B` and `e` is `h` times a monomial. -/
def MonomialQuotientValue (A B : String → 𝕜) (N : MonomialBases 𝕜) (p q i j : ℤ) (e h : Expr) : Prop :=
  DefinedWithPowers I P A e → DefinedWithPowers I P B h ∧ evalWithPowers I P A e = evalWithPowers I P B h * N.monomial p q i j

variable (I P) in
/-- `k` is a monomial at `B`. -/
def MonomialFactor (B : String → 𝕜) (N : MonomialBases 𝕜) (p q i j : ℤ) (k : Expr) : Prop :=
  DefinedWithPowers I P B k ∧ evalWithPowers I P B k = N.monomial p q i j

namespace MonomialFactor

theorem one : MonomialFactor I P B N 0 0 0 0 (.int 1) := ⟨trivial, by simp [evalWithPowers, N.monomial_zero]⟩

theorem mul (h₁ : MonomialFactor I P B N p q i j e) (h₂ : MonomialFactor I P B N p' q' i' j' e') :
    MonomialFactor I P B N (p + p') (q + q') (i + i') (j + j') (.app2 .mul e e') :=
  ⟨⟨h₁.1, h₂.1⟩, by simp only [evalWithPowers, h₁.2, h₂.2, N.monomial_add]⟩

theorem pow (K : PowerDerivativeLaws I P) (h₁ : MonomialFactor I P B N p q i j e) (hu : HasIntegerValue I P B u z) :
    MonomialFactor I P B N (p * z) (q * z) (i * z) (j * z) (.pow e u) := by
  refine ⟨⟨h₁.1, hu.1, .inr ?_⟩, ?_⟩
  · rw [h₁.2, hu.2]
    exact K.int_defined _ _ (N.monomial_ne _ _ _ _)
  · rw [show evalWithPowers I P B (.pow e u) = P.pow (evalWithPowers I P B e) (evalWithPowers I P B u) from rfl, h₁.2, hu.2,
      K.pow_int, N.monomial_mul]

/-- `d + δ² y²` for a constant `d` of value `w`, if `w + t²` is a monomial. -/
theorem add_square (S : SubstitutedVariableValue I P A B x δe δ t) (K : PowerDerivativeLaws I P)
    (hd : DefinedWithPowers I P B d ∧ evalWithPowers I P B d = w) (h : w + t ^ 2 = N.monomial p q i j) :
    MonomialFactor I P B N p q i j
      (.app2 .add d (.app2 .mul (.pow δe (.int 2)) (.pow (.var x) (.int 2)))) := by
  refine ⟨⟨hd.1, definedWithPowers_square S.scale.1, definedWithPowers_square trivial⟩, ?_⟩
  simp only [evalWithPowers, S.scale.2, Int.cast_ofNat, K.pow_two, hd.2, ← h, ← S.y]
  ring

/-- `d - δ² y²`. -/
theorem sub_delta_sq_mul_x_sq (S : SubstitutedVariableValue I P A B x δe δ t) (K : PowerDerivativeLaws I P)
    (hd : DefinedWithPowers I P B d ∧ evalWithPowers I P B d = w) (h : w - t ^ 2 = N.monomial p q i j) :
    MonomialFactor I P B N p q i j (.app2 .add d (.app2 .mul (.app2 .mul (.int (-1))
      (.pow δe (.int 2))) (.pow (.var x) (.int 2)))) := by
  refine ⟨⟨hd.1, ⟨trivial, definedWithPowers_square S.scale.1⟩, definedWithPowers_square trivial⟩, ?_⟩
  simp only [evalWithPowers, S.scale.2, Int.cast_ofNat, K.pow_two, hd.2, ← h, ← S.y, Int.cast_neg,
    Int.cast_one]
  ring

/-- `d - y²`. -/
theorem sub_square_var (K : PowerDerivativeLaws I P) (hy : B x = t)
    (hd : DefinedWithPowers I P B d ∧ evalWithPowers I P B d = w) (h : w - t ^ 2 = N.monomial p q i j) :
    MonomialFactor I P B N p q i j (.app2 .add d (.app2 .mul (.int (-1)) (.pow (.var x) (.int 2)))) := by
  refine ⟨⟨hd.1, trivial, definedWithPowers_square trivial⟩, ?_⟩
  simp only [evalWithPowers, Int.cast_ofNat, K.pow_two, hd.2, ← h, hy, Int.cast_neg, Int.cast_one]
  ring

/-- `d + y² / b²`. -/
theorem add_square_div (K : PowerDerivativeLaws I P) (hy : B x = t) (hl : B l ≠ 0)
    (hd : DefinedWithPowers I P B d ∧ evalWithPowers I P B d = w) (h : w + (t / B l) ^ 2 = N.monomial p q i j) :
    MonomialFactor I P B N p q i j (.app2 .add d (.app2 .mul (.pow (.var x) (.int 2))
      (.pow (.pow (.var l) (.int 2)) (.int (-1))))) := by
  have e : evalWithPowers I P B (.pow (.var l) (.int 2)) = B l ^ 2 := by
    simp only [evalWithPowers, Int.cast_ofNat, K.pow_two]
  refine ⟨⟨hd.1, definedWithPowers_square trivial, definedWithPowers_square trivial, trivial,
    .inl ⟨rfl, -1, by simp [evalWithPowers], fun _ => e ▸ pow_ne_zero 2 hl⟩⟩, ?_⟩
  simp only [evalWithPowers, Int.cast_ofNat, K.pow_two, hd.2, ← h, hy, Int.cast_neg, Int.cast_one,
    K.pow_neg_one]
  ring

/-- `d - y² / b²`. -/
theorem sub_square_div (K : PowerDerivativeLaws I P) (hy : B x = t) (hl : B l ≠ 0)
    (hd : DefinedWithPowers I P B d ∧ evalWithPowers I P B d = w) (h : w - (t / B l) ^ 2 = N.monomial p q i j) :
    MonomialFactor I P B N p q i j (.app2 .add d (.app2 .mul (.app2 .mul (.int (-1))
      (.pow (.var x) (.int 2))) (.pow (.pow (.var l) (.int 2)) (.int (-1))))) := by
  have e : evalWithPowers I P B (.pow (.var l) (.int 2)) = B l ^ 2 := by
    simp only [evalWithPowers, Int.cast_ofNat, K.pow_two]
  refine ⟨⟨hd.1, ⟨trivial, definedWithPowers_square trivial⟩, definedWithPowers_square trivial, trivial,
    .inl ⟨rfl, -1, by simp [evalWithPowers], fun _ => e ▸ pow_ne_zero 2 hl⟩⟩, ?_⟩
  simp only [evalWithPowers, Int.cast_ofNat, K.pow_two, hd.2, ← h, hy, Int.cast_neg, Int.cast_one,
    K.pow_neg_one]
  ring

/-- `d + y²`. -/
theorem add_square_var (K : PowerDerivativeLaws I P) (hy : B x = t)
    (hd : DefinedWithPowers I P B d ∧ evalWithPowers I P B d = w) (h : w + t ^ 2 = N.monomial p q i j) :
    MonomialFactor I P B N p q i j (.app2 .add d (.pow (.var x) (.int 2))) := by
  refine ⟨⟨hd.1, definedWithPowers_square trivial⟩, ?_⟩
  simp only [evalWithPowers, Int.cast_ofNat, K.pow_two, hd.2, ← h, hy]

/-- `δ y`. -/
theorem scaled (S : SubstitutedVariableValue I P A B x δe δ t) (h : t = N.monomial p q i j) :
    MonomialFactor I P B N p q i j (.app2 .mul δe (.var x)) :=
  ⟨⟨S.scale.1, trivial⟩, by simp only [evalWithPowers, S.scale.2, S.y, h]⟩

theorem var (h : B x = N.monomial p q i j) : MonomialFactor I P B N p q i j (.var x) := ⟨trivial, h⟩

end MonomialFactor

namespace MonomialQuotientValue

theorem of_equalValues (h₀ : EqualValues I P A B e h) : MonomialQuotientValue I P A B N 0 0 0 0 e h := fun hd => by
  rw [N.monomial_zero, mul_one]
  exact ⟨(h₀ hd).1, (h₀ hd).2.symm⟩

theorem equalValues (h₀ : MonomialQuotientValue I P A B N p q i j e h) (hp : p = 0) (hq : q = 0) (hi : i = 0)
    (hj : j = 0) : EqualValues I P A B e h := fun hd => by
  subst hp hq hi hj
  obtain ⟨d, e⟩ := h₀ hd
  exact ⟨d, by rw [e, N.monomial_zero, mul_one]⟩

theorem mul (h₁ : MonomialQuotientValue I P A B N p q i j e h) (h₂ : MonomialQuotientValue I P A B N p' q' i' j' e' h') :
    MonomialQuotientValue I P A B N (p + p') (q + q') (i + i') (j + j') (.app2 .mul e e') (.app2 .mul h h') :=
  fun hd => by
  obtain ⟨d₁, e₁⟩ := h₁ hd.1
  obtain ⟨d₂, e₂⟩ := h₂ hd.2
  refine ⟨⟨d₁, d₂⟩, ?_⟩
  simp only [evalWithPowers, e₁, e₂, N.monomial_add]
  ring

/-- A power with an integer parameter as exponent. -/
theorem pow (K : PowerDerivativeLaws I P) (h₁ : MonomialQuotientValue I P A B N p q i j e h) (hl : A l = z)
    (hB : B l = A l) :
    MonomialQuotientValue I P A B N (p * z) (q * z) (i * z) (j * z) (.pow e (.var l)) (.pow h (.var l)) :=
  fun hd => by
  obtain ⟨h0, ev⟩ : evalWithPowers I P A e ≠ 0 ∧ evalWithPowers I P A (.pow e (.var l)) = evalWithPowers I P A e ^ z := by
    obtain ⟨-, -, h | h⟩ := hd
    · exact absurd h.1 (by simp [Expr.closed])
    · refine ⟨K.ne_zero _ _ h, ?_⟩
      rw [show evalWithPowers I P A (.pow e (.var l)) = P.pow (evalWithPowers I P A e) (A l) from rfl, hl, K.pow_int]
  obtain ⟨d₁, e₁⟩ := h₁ hd.1
  rw [e₁] at h0 ev
  have h2 := left_ne_zero_of_mul h0
  refine ⟨⟨d₁, trivial, .inr ?_⟩, ?_⟩
  · rw [show evalWithPowers I P B (.var l) = B l from rfl, hB, hl]
    exact K.int_defined _ _ h2
  · rw [ev, show evalWithPowers I P B (.pow h (.var l)) = P.pow (evalWithPowers I P B h) (B l) from rfl, hB, hl,
      K.pow_int, mul_zpow, N.monomial_mul]

/-- A sum of two terms with the same monomial. -/
theorem add (h₁ : MonomialQuotientValue I P A B N p q i j e h) (h₂ : MonomialQuotientValue I P A B N p' q' i' j' e' h')
    (hp : p' = p) (hq : q' = q) (hi : i' = i) (hj : j' = j) :
    MonomialQuotientValue I P A B N p q i j (.app2 .add e e') (.app2 .add h h') := fun hd => by
  subst hp hq hi hj
  obtain ⟨d₁, e₁⟩ := h₁ hd.1
  obtain ⟨d₂, e₂⟩ := h₂ hd.2
  exact ⟨⟨d₁, d₂⟩, by simp only [evalWithPowers, e₁, e₂, add_mul]⟩

/-- A sum of two terms, written backwards. -/
theorem add_rev (h₁ : MonomialQuotientValue I P A B N p q i j e h) (h₂ : MonomialQuotientValue I P A B N p' q' i' j' e' h')
    (hp : p' = p) (hq : q' = q) (hi : i' = i) (hj : j' = j) :
    MonomialQuotientValue I P A B N p q i j (.app2 .add e e') (.app2 .add h' h) := fun hd => by
  obtain ⟨d, e⟩ := h₁.add h₂ hp hq hi hj hd
  exact ⟨⟨d.2, d.1⟩, by rw [e]; simp only [evalWithPowers]; ring⟩

/-- `G(φ) ^ m` as a factor on the left, for a monomial `G(φ)`. -/
theorem mul_power_left (K : PowerDerivativeLaws I P) (hG : evalWithPowers I P A e = N.monomial p q i j) (hm : A m = z)
    (h₂ : MonomialQuotientValue I P A B N p' q' i' j' e' h') :
    MonomialQuotientValue I P A B N (p * z + p') (q * z + q') (i * z + i') (j * z + j')
      (.app2 .mul (.pow e (.var m)) e') h' := fun hd => by
  obtain ⟨d₂, e₂⟩ := h₂ hd.2
  refine ⟨d₂, ?_⟩
  rw [show evalWithPowers I P A (.app2 .mul (.pow e (.var m)) e') =
    P.pow (evalWithPowers I P A e) (A m) * evalWithPowers I P A e' from rfl, hG, hm, K.pow_int, e₂, N.monomial_add,
    N.monomial_mul]
  ring

/-- `G(φ) ^ m` as a factor on the right. -/
theorem mul_power_right (K : PowerDerivativeLaws I P) (hG : evalWithPowers I P A e = N.monomial p q i j) (hm : A m = z)
    (h₂ : MonomialQuotientValue I P A B N p' q' i' j' e' h') :
    MonomialQuotientValue I P A B N (p * z + p') (q * z + q') (i * z + i') (j * z + j')
      (.app2 .mul e' (.pow e (.var m))) h' := fun hd => by
  obtain ⟨d, e⟩ := h₂.mul_power_left K hG hm ⟨hd.2, hd.1⟩
  refine ⟨d, e ▸ ?_⟩
  simp only [evalWithPowers]
  ring

/-- `G(φ)` as a factor on the right. -/
theorem mul_monomial_right (hG : evalWithPowers I P A e = N.monomial p q i j)
    (h₂ : MonomialQuotientValue I P A B N p' q' i' j' e' h') :
    MonomialQuotientValue I P A B N (p + p') (q + q') (i + i') (j + j') (.app2 .mul e' e) h' := fun hd => by
  obtain ⟨d₂, e₂⟩ := h₂ hd.1
  refine ⟨d₂, ?_⟩
  rw [show evalWithPowers I P A (.app2 .mul e' e) = evalWithPowers I P A e' * evalWithPowers I P A e from rfl, hG, e₂,
    N.monomial_add]
  ring

/-- `G(φ) ^ m` alone. -/
theorem monomial_pow_div_factor (K : PowerDerivativeLaws I P) (hG : evalWithPowers I P A e = N.monomial p q i j) (hm : A m = z)
    (hh : MonomialFactor I P B N p' q' i' j' h) :
    MonomialQuotientValue I P A B N (p * z - p') (q * z - q') (i * z - i') (j * z - j') (.pow e (.var m)) h :=
  fun _ => by
  refine ⟨hh.1, ?_⟩
  rw [show evalWithPowers I P A (.pow e (.var m)) = P.pow (evalWithPowers I P A e) (A m) from rfl, hG, hm, K.pow_int,
    hh.2, ← N.monomial_add, ← N.monomial_mul]
  congr 1 <;> ring

/-- A monomial `G(φ)` against a factor `u`. -/
theorem monomial_div_factor (hG : evalWithPowers I P A e = N.monomial p q i j) (hh : MonomialFactor I P B N p' q' i' j' u) :
    MonomialQuotientValue I P A B N (p - p') (q - q') (i - i') (j - j') e u := fun _ =>
  ⟨hh.1, by rw [hG, hh.2, ← N.monomial_add]; congr 1 <;> ring⟩

/-- `d G(φ)` against `d`. -/
theorem const_mul_monomial (hd : EqualValues I P A B d d) (hG : evalWithPowers I P A e = N.monomial p q i j) :
    MonomialQuotientValue I P A B N p q i j (.app2 .mul d e) d := fun h =>
  ⟨(hd h.1).1, by rw [(hd h.1).2, ← hG]; rfl⟩

/-- `G(φ) ^ m` against `h ^ (m + z)`, for any exponent `m`. -/
theorem shift_exponent (K : PowerDerivativeLaws I P) (h₁ : EqualValues I P A B e h) (h0 : evalWithPowers I P A e = N.monomial p q i j)
    (hu : DefinedWithPowers I P B u) (hv : evalWithPowers I P B u = A m + z) :
    MonomialQuotientValue I P A B N (p * -z) (q * -z) (i * -z) (j * -z) (.pow e (.var m)) (.pow h u) :=
  fun hd => by
  have hp : P.powDefined (evalWithPowers I P A e) (A m) := by
    obtain ⟨-, -, h | h⟩ := hd
    · exact absurd h.1 (by simp [Expr.closed])
    · exact h
  obtain ⟨d₁, e₁⟩ := h₁ hd.1
  refine ⟨⟨d₁, hu, .inr ?_⟩, ?_⟩
  · rw [e₁, hv]
    exact K.shift_defined _ _ _ hp
  · rw [show evalWithPowers I P B (.pow h u) = P.pow (evalWithPowers I P B h) (evalWithPowers I P B u) from rfl, e₁, hv,
      K.pow_add_int _ _ _ (K.ne_zero _ _ hp), N.monomial_mul, ← h0, zpow_neg, mul_assoc,
      mul_inv_cancel₀ (zpow_ne_zero _ (K.ne_zero _ _ hp)), mul_one]
    rfl

/-- A factor of the new integrand on the right. -/
theorem div_factor_right (h₁ : MonomialQuotientValue I P A B N p q i j e h) (h₂ : MonomialFactor I P B N p' q' i' j' u) :
    MonomialQuotientValue I P A B N (p - p') (q - q') (i - i') (j - j') e (.app2 .mul h u) := fun hd => by
  obtain ⟨d₁, e₁⟩ := h₁ hd
  refine ⟨⟨d₁, h₂.1⟩, ?_⟩
  rw [e₁, show evalWithPowers I P B (.app2 .mul h u) = evalWithPowers I P B h * evalWithPowers I P B u from rfl, h₂.2,
    mul_assoc, ← N.monomial_add]
  congr 2 <;> ring

/-- A factor of the new integrand on the left. -/
theorem div_factor_left (h₁ : MonomialQuotientValue I P A B N p q i j e h) (h₂ : MonomialFactor I P B N p' q' i' j' u) :
    MonomialQuotientValue I P A B N (p - p') (q - q') (i - i') (j - j') e (.app2 .mul u h) := fun hd => by
  obtain ⟨d, e⟩ := h₁.div_factor_right h₂ hd
  exact ⟨⟨d.2, d.1⟩, by rw [e]; simp only [evalWithPowers]; ring⟩

/-- The exponents in another form. -/
theorem congr (h₁ : MonomialQuotientValue I P A B N p q i j e h) (hp : p = p') (hq : q = q') (hi : i = i')
    (hj : j = j') : MonomialQuotientValue I P A B N p' q' i' j' e h := by
  subst hp hq hi hj
  exact h₁

end MonomialQuotientValue

/-! ### The constant factor -/

theorem ConstantValue.one {N₀ : String} : ConstantValue I P env x N₀ (.int 1) 1 := fun _ _ =>
  ⟨trivial, Int.cast_one⟩

theorem ConstantValue.add {N₀ : String} (h₁ : ConstantValue I P env x N₀ e v) (h₂ : ConstantValue I P env x N₀ e' v') :
    ConstantValue I P env x N₀ (.app2 .add e e') (v + v') := fun E hE =>
  ⟨⟨(h₁ E hE).1, (h₂ E hE).1⟩, by simp only [evalWithPowers, (h₁ E hE).2, (h₂ E hE).2]⟩

/-- `e ^ u` for an exponent with an integer value. -/
theorem ConstantValue.pow_int {N₀ : String} (K : PowerDerivativeLaws I P) (h₁ : ConstantValue I P env x N₀ e v)
    (h0 : v ≠ 0) (h₂ : ConstantValue I P env x N₀ u v') (hz : v' = z) :
    ConstantValue I P env x N₀ (.pow e u) (v ^ z) := fun E hE => by
  subst hz
  refine ⟨⟨(h₁ E hE).1, (h₂ E hE).1, .inr ?_⟩, ?_⟩
  · rw [(h₁ E hE).2, (h₂ E hE).2]
    exact K.int_defined _ _ h0
  · rw [show evalWithPowers I P E (.pow e u) = P.pow (evalWithPowers I P E e) (evalWithPowers I P E u) from rfl,
      (h₁ E hE).2, (h₂ E hE).2, K.pow_int]

/-- The base of a power with a parameter as exponent. -/
theorem PowerDerivativeLaws.base_ne_zero_of_pow_defined (K : PowerDerivativeLaws I P) {F e : Expr}
    (ho : (Expr.pow e (.var m)).occurs F = true) (hF : DefinedWithPowers I P A F) : evalWithPowers I P A e ≠ 0 := by
  obtain ⟨-, -, h | h⟩ := (definedWithPowers_of_occurs rfl F ho).1 hF
  · exact absurd h.1 (by simp [Expr.closed])
  · exact K.ne_zero _ _ h

/-- A parameter with the condition `m = 1` as a factor. -/
theorem evalWithPowers_mul_of_parameter_eq_one {e : Expr} {v w : 𝕜} (hm : ConditionHoldsWithPowers I P env (.eq (.var m) (.int 1)))
    (hx : m ≠ x) (h : evalWithPowers I P (Function.update env x v) e = w) :
    evalWithPowers I P (Function.update env x v) (.app2 .mul (.var m) e) = w := by
  have h1 : env m = 1 := hm.2.2.trans Int.cast_one
  simp only [evalWithPowers, Function.update_of_ne hx, h1, one_mul] at h ⊢
  exact h

/-! ### The substitution -/

/-- `T` and the companion function `C`: `T' = σ C ^ i T ^ j` and `ε₀ + ε₁ T² = C ^ l`. -/
structure TrigPair (I : FieldInterpretation 𝕜) (P : PowerExtension I) (o : UnaryOperation) (T C : 𝕜 → 𝕜) (D : 𝕜 → Prop)
    (σ ε₀ ε₁ : 𝕜) (i j l : ℤ) : Prop where
  σ_ne : σ ≠ 0
  eval : ∀ E e, evalWithPowers I P E (.app1 o e) = T (evalWithPowers I P E e)
  defined : ∀ E e, DefinedWithPowers I P E e → D (evalWithPowers I P E e) → DefinedWithPowers I P E (.app1 o e)
  deriv : ∀ u, D u → HasStrictDerivAt T (σ * (C u ^ i * T u ^ j)) u
  square : ∀ u, D u → ε₀ + ε₁ * T u ^ 2 = C u ^ l

variable {F H g κe : Expr} {N₀ : String} {a k κ γ σ ε₀ ε₁ : 𝕜} {o : UnaryOperation} {T C : 𝕜 → 𝕜}
  {D : 𝕜 → Prop} {cs : List Condition}

/-- `∫ F dx = κ (∫ H dy)[y = γ T(φ)]`, if `F` is `H` times the constant times `T'(φ)`. -/
theorem substitutionHoldsForAllExponents_of_trig_pair (hN : N₀ ≠ x) (S : TrigPair I P o T C D σ ε₀ ε₁ i j z)
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → ∃ a k γ κ : 𝕜,
      TrigFunctionOfFrame I P env x N₀ o φ g κe a k γ κ ∧
      ∀ v, DefinedWithPowers I P (Function.update env x v) F → D (a + k * v) ∧ C (a + k * v) ≠ 0 ∧
        ∃ α β t : 𝕜, α ≠ 0 ∧ β ≠ 0 ∧ t ≠ 0 ∧ T (a + k * v) ^ j = t ^ j ∧ ∀ N : MonomialBases 𝕜,
          N.a = α → N.b = β → N.c = C (a + k * v) → N.t = t → evalWithPowers I P (Function.update env x v) φ = a + k * v →
          ∃ p q : ℤ, N.a ^ p * N.b ^ q = κ * σ * k * γ ∧
            MonomialQuotientValue I P (Function.update env x v) (Function.update env x (γ * T (a + k * v)))
              N p q i j F H) :
    SubstitutionHoldsForAllExponents I P x cs F (.app2 .mul κe (.var N₀)) [(N₀, H)] [(N₀, g)] :=
  substitutionHoldsForAllExponents_const_mul_apply_linear S.eval hN fun env hc => by
    obtain ⟨a, k, γ, κ, ln, h⟩ := h env hc
    refine ⟨a, k, γ, κ, ln, fun v hF => ?_⟩
    obtain ⟨hD, h0, α, β, t, hα, hβ, ht, hj, h⟩ := h v hF
    have hφ := ln.arg _ (.update v)
    rw [Function.update_self] at hφ
    obtain ⟨p, q, hκ, hm⟩ := h ⟨α, β, _, t, hα, hβ, h0, ht⟩ rfl rfl rfl rfl hφ.2
    refine ⟨_, S.deriv _ hD, .of_deriv (S.deriv _ hD) (mul_ne_zero S.σ_ne (mul_ne_zero
      (zpow_ne_zero _ h0) (hj ▸ zpow_ne_zero _ ht))), S.defined _ _ hφ.1 (hφ.2 ▸ hD), fun hd => ?_⟩
    obtain ⟨d, e⟩ := hm hd
    refine ⟨d, ?_⟩
    rw [e, MonomialBases.monomial, hκ, hj]
    ring

/-- `substitutionHoldsForAllExponents_of_trig_pair` away from the zeros of `C(φ)`. -/
theorem trig_substitution_holds_away_from_companion_zeros {o₁ : UnaryOperation} {C' : 𝕜 → 𝕜} {μ α₁ β₁ : 𝕜} (hN : N₀ ≠ x)
    (S : TrigPair I P o T C D σ ε₀ ε₁ i j z) (S₁ : HasCofactorDerivative C C' μ α₁ β₁)
    (h0 : ∀ u, C u = 0 → C' u ≠ 0) (hC : ∀ E e, evalWithPowers I P E (.app1 o₁ e) = C (evalWithPowers I P E e))
    (hD : ∀ E e, DefinedWithPowers I P E e → DefinedWithPowers I P E (.app1 o₁ e))
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → ∃ a k γ κ : 𝕜,
      TrigFunctionOfFrame I P env x N₀ o φ g κe a k γ κ ∧
      ∀ v, DefinedWithPowers I P (Function.update env x v) (undefinedAtZerosOf F [.app1 o₁ φ]) →
        D (a + k * v) ∧ C (a + k * v) ≠ 0 ∧
        ∃ α β t : 𝕜, α ≠ 0 ∧ β ≠ 0 ∧ t ≠ 0 ∧ T (a + k * v) ^ j = t ^ j ∧ ∀ N : MonomialBases 𝕜,
          N.a = α → N.b = β → N.c = C (a + k * v) → N.t = t →
          evalWithPowers I P (Function.update env x v) φ = a + k * v →
          ∃ p q : ℤ, N.a ^ p * N.b ^ q = κ * σ * k * γ ∧
            MonomialQuotientValue I P (Function.update env x v) (Function.update env x (γ * T (a + k * v)))
              N p q i j F H) :
    ExcludedPointsAreIsolatedForAllExponents I P x cs F [.app1 o₁ φ] ∧
      SubstitutionHoldsForAllExponents I P x cs (undefinedAtZerosOf F [.app1 o₁ φ]) (.app2 .mul κe (.var N₀)) [(N₀, H)]
        [(N₀, g)] := by
  refine ⟨fun env hcs t _ e he => ?_, substitutionHoldsForAllExponents_of_trig_pair (φ := φ) hN S fun env hc => ?_⟩
  · obtain rfl := List.mem_singleton.1 he
    obtain ⟨a, k, γ, κ, ln, -⟩ := h env hcs
    have := Toolkit.eventually_ne_zero_of_hasDerivAt ((S₁.deriv (a + k * t)).hasDerivAt.comp t
      (hasStrictDerivAt_affine a k t).hasDerivAt) fun h =>
        mul_ne_zero (mul_ne_zero S₁.σ_ne (h0 _ h)) ln.k_ne
    refine this.mono fun v hv => ⟨hD _ _ (ln.arg _ (.update v)).1, ?_⟩
    rw [hC, (ln.arg _ (.update v)).2, Function.update_self]
    exact hv
  · obtain ⟨a, k, γ, κ, ln, h⟩ := h env hc
    refine ⟨a, k, γ, κ, ln, fun v hF => ?_⟩
    obtain ⟨hD, hc, α, β, t, hα, hβ, ht, hj, h⟩ := h v hF
    refine ⟨hD, hc, α, β, t, hα, hβ, ht, hj, fun N h₁ h₂ h₃ h₄ h₅ => ?_⟩
    obtain ⟨p, q, hκ, hm⟩ := h N h₁ h₂ h₃ h₄ h₅
    exact ⟨p, q, hκ, fun hd => by
      rw [evalWithPowers_excludedExpressionsNonzero]
      exact hm ((definedWithPowers_excludedExpressionsNonzero I P _ _ _).1 hd).1⟩

section Functions

variable (Q : TrigAndExpLaws I)
include Q

theorem TrigPair.sin : TrigPair I P .sin I.sin I.cos (fun _ => True) 1 1 (-1) 1 0 2 where
  σ_ne := one_ne_zero
  eval _ _ := rfl
  defined _ _ h _ := h
  deriv u _ := by simpa using (HasCofactorDerivative.sin Q).deriv u
  square u _ := by
    have := Q.sq u
    simp only [zpow_ofNat]
    linear_combination -this

theorem TrigPair.cos : TrigPair I P .cos I.cos I.sin (fun _ => True) (-1) 1 (-1) 1 0 2 where
  σ_ne := neg_ne_zero.2 one_ne_zero
  eval _ _ := rfl
  defined _ _ h _ := h
  deriv u _ := by simpa using (HasCofactorDerivative.cos Q).deriv u
  square u _ := by
    have := Q.sq u
    simp only [zpow_ofNat]
    linear_combination -this

theorem TrigPair.tan :
    TrigPair I P .tan I.tan I.cos (fun u => I.cos u ≠ 0) 1 1 1 (-2) 0 (-2) where
  σ_ne := one_ne_zero
  eval _ _ := rfl
  defined _ _ h h' := ⟨h, Q.tan_of _ h'⟩
  deriv u h := by
    refine ((HasQuadraticDerivativeOn.tan Q).deriv u (Q.tan_of _ h)).congr_deriv ?_
    rw [zpow_zero, mul_one, zpow_neg, zpow_ofNat, Q.cos_sq_eq_inv_one_add_tan_sq u h, inv_inv]
    ring
  square u h := by
    rw [zpow_neg, zpow_ofNat, Q.cos_sq_eq_inv_one_add_tan_sq u h, inv_inv, one_mul]

theorem TrigPair.cot :
    TrigPair I P .cot (I.fn .cot) I.sin (fun u => I.sin u ≠ 0) (-1) 1 1 (-2) 0 (-2) where
  σ_ne := neg_ne_zero.2 one_ne_zero
  eval _ _ := rfl
  defined _ _ h h' := ⟨h, Q.cot_of _ h'⟩
  deriv u h := by
    refine ((HasQuadraticDerivativeOn.cot Q).deriv u (Q.cot_of _ h)).congr_deriv ?_
    rw [zpow_zero, mul_one, zpow_neg, zpow_ofNat, Q.sin_sq_eq_inv_one_add_cot_sq u h, inv_inv]
    ring
  square u h := by
    rw [zpow_neg, zpow_ofNat, Q.sin_sq_eq_inv_one_add_cot_sq u h, inv_inv, one_mul]

theorem TrigPair.sec :
    TrigPair I P .sec (I.fn .sec) I.tan (fun u => I.cos u ≠ 0) 1 (-1) 1 1 1 2 where
  σ_ne := one_ne_zero
  eval _ _ := rfl
  defined _ _ h h' := ⟨h, Q.sec_of _ h'⟩
  deriv u h := by
    have h1 := (hasStrictDerivAt_inv h).comp u ((HasCofactorDerivative.cos Q).deriv u)
    rw [show I.fn .sec = fun w => (I.cos w)⁻¹ from funext Q.sec_eq]
    refine h1.congr_deriv ?_
    simp only [Q.tan_eq, zpow_one]
    field_simp
  square u h := by
    have := Q.sq u
    simp only [Q.sec_eq, Q.tan_eq, zpow_ofNat]
    field_simp
    linear_combination -this

theorem TrigPair.csc :
    TrigPair I P .csc (I.fn .csc) (I.fn .cot) (fun u => I.sin u ≠ 0) (-1) (-1) 1 1 1 2 where
  σ_ne := neg_ne_zero.2 one_ne_zero
  eval _ _ := rfl
  defined _ _ h h' := ⟨h, Q.csc_of _ h'⟩
  deriv u h := by
    have h1 := (hasStrictDerivAt_inv h).comp u ((HasCofactorDerivative.sin Q).deriv u)
    rw [show I.fn .csc = fun w => (I.sin w)⁻¹ from funext Q.csc_eq]
    refine h1.congr_deriv ?_
    simp only [Q.cot_eq, zpow_one]
    field_simp
  square u h := by
    have := Q.sq u
    simp only [Q.csc_eq, Q.cot_eq, zpow_ofNat]
    field_simp
    linear_combination -this

end Functions

/-! ### The new variable `γ T(φ)` -/

/-- `d T(φ) / δ` as the new variable. -/
theorem TrigSubstitutionFrame.scaled_trig_function_over_delta (fr : TrigSubstitutionFrame I P env x N₀ φ δe κe a k δ κ) (K : PowerDerivativeLaws I P)
    (hd : ConstantValue I P env x N₀ d w) (hw : w ≠ 0) (o : UnaryOperation) :
    TrigFunctionOfFrame I P env x N₀ o φ (.app2 .mul (.app2 .mul d (.app1 o φ)) (.pow δe (.int (-1)))) κe
      a k (w * δ⁻¹) κ where
  k_ne := fr.k_ne
  γ_ne := mul_ne_zero hw (inv_ne_zero fr.δ_ne)
  arg := fr.arg
  sub E hE := by
    obtain ⟨h₁, h₂⟩ := (fr.trig_function_over_delta K o).sub E hE
    refine ⟨fun h => ⟨⟨(hd E hE).1, h⟩, (h₁ h).2⟩, ?_⟩
    rw [show evalWithPowers I P E (.app2 .mul (.app2 .mul d (.app1 o φ)) (.pow δe (.int (-1)))) =
      evalWithPowers I P E d * evalWithPowers I P E (.app2 .mul (.app1 o φ) (.pow δe (.int (-1)))) by
      simp only [evalWithPowers]; ring, h₂, (hd E hE).2, mul_assoc]
  factor := fr.factor

/-- `d T(φ)` as the new variable. -/
theorem TrigSubstitutionFrame.scaled_trig_function (fr : TrigSubstitutionFrame I P env x N₀ φ (.int 1) κe a k 1 κ)
    (hd : ConstantValue I P env x N₀ d w) (hw : w ≠ 0) (o : UnaryOperation) :
    TrigFunctionOfFrame I P env x N₀ o φ (.app2 .mul d (.app1 o φ)) κe a k w κ where
  k_ne := fr.k_ne
  γ_ne := hw
  arg := fr.arg
  sub E hE := ⟨fun h => ⟨(hd E hE).1, h⟩, by simp only [evalWithPowers, (hd E hE).2]⟩
  factor := fr.factor

/-- `T(φ)` as the new variable. -/
theorem TrigSubstitutionFrame.trig_function_unscaled (fr : TrigSubstitutionFrame I P env x N₀ φ (.int 1) κe a k 1 κ) (o : UnaryOperation) :
    TrigFunctionOfFrame I P env x N₀ o φ (.app1 o φ) κe a k 1 κ where
  k_ne := fr.k_ne
  γ_ne := one_ne_zero
  arg := fr.arg
  sub _ _ := ⟨id, (one_mul _).symm⟩
  factor := fr.factor

/-- The values at `v` and at `y`, where `δ y = s`. -/
theorem TrigSubstitutionFrame.substitutedVariableValue_of_eq (fr : TrigSubstitutionFrame I P env x N₀ φ δe κe a k δ κ) (v y s : 𝕜) (hy : δ * y = s) :
    SubstitutedVariableValue I P (Function.update env x v) (Function.update env x y) x δe δ s where
  off m h := by rw [Function.update_of_ne h, Function.update_of_ne h]
  δ_ne := fr.δ_ne
  scale := fr.scale _ (.update _)
  y := by rw [Function.update_self, hy]

/-- `m = 2 j - 1`, if `(m + 1) / 2` is an integer. -/
theorem exists_eq_two_mul_sub_one_of_half_succ_int (K : PowerDerivativeLaws I P) (h : ConditionHoldsWithPowers I P env
    (.int (.app2 .mul (.app2 .add (.var m) (.int 1)) (.pow (.int 2) (.int (-1)))))) :
    ∃ j : ℤ, env m = ((2 * j - 1 : ℤ) : 𝕜) := by
  obtain ⟨j, hj⟩ := h.2
  have hj := (I.toInt?_eq _ _).1 hj
  simp only [evalWithPowers, Int.cast_one, Int.cast_neg, Int.cast_ofNat, K.pow_neg_one] at hj
  refine ⟨j, ?_⟩
  push_cast
  linear_combination 2 * hj

theorem exists_eq_two_mul_sub_of_half_sum_int {n : String} {k : ℤ} (K : PowerDerivativeLaws I P) (h : ConditionHoldsWithPowers I P env
    (.int (.app2 .mul (.app2 .add (.var m) (.var n)) (.pow (.int 2) (.int (-1))))))
    (hn : env n = k) : ∃ j : ℤ, env m = ((2 * j - k : ℤ) : 𝕜) := by
  obtain ⟨j, hj⟩ := h.2
  have hj := (I.toInt?_eq _ _).1 hj
  simp only [evalWithPowers, Int.cast_one, Int.cast_neg, Int.cast_ofNat, K.pow_neg_one, hn] at hj
  refine ⟨j, ?_⟩
  push_cast
  linear_combination 2 * hj

/-- `m ^ 2` for a parameter `m`. -/
theorem SubstitutedVariableValue.square (S : SubstitutedVariableValue I P A B x δe δ t) (K : PowerDerivativeLaws I P) (h : m ≠ x) :
    DefinedWithPowers I P B (.pow (.var m) (.int 2)) ∧ evalWithPowers I P B (.pow (.var m) (.int 2)) = A m ^ 2 :=
  ⟨definedWithPowers_square trivial, by simp only [evalWithPowers, Int.cast_ofNat, K.pow_two, S.off m h]⟩

theorem EqualValues.of_value (hd : DefinedWithPowers I P B h) (h₀ : evalWithPowers I P B h = evalWithPowers I P A e) :
    EqualValues I P A B e h := fun _ => ⟨hd, h₀⟩

/-- An expression with the value of `y`. -/
theorem EqualValues.expression_to_variable (h : evalWithPowers I P A e = B x) : EqualValues I P A B e (.var x) :=
  fun _ => ⟨trivial, h.symm⟩

end OSR.FractionalPower
