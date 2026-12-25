module

public import OSR.Toolkit.TrigCarry
import OSR.Toolkit.TrigExcluded

@[expose] public section

/-!
# Integrands of sin and cos with `y = tan(φ) / δ` or `y = cot(φ) / δ`

With `t = tan φ` and `q = 1 + t²`, `cos² φ = 1 / q` and `sin² φ = t² / q`.  `Down r j e h` says that
`e = r h / q ^ j`.  It holds for the parts of an integrand that Rubi's rules use, products add the
exponents `j`, and an integer power multiplies them.  `EqualValuesUpToPowerQuotient.equalValuesUpToFactor_div_pow` and its siblings collect all
powers of `q` in the denominator of the new integrand.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} {x N m n p : String}
  {F H R φ δe κe : Expr} {env : String → 𝕜} {a k δ κ : 𝕜}
  {A B : String → 𝕜} {t s c q r r' : 𝕜} {j j' i : ℤ} {e e' h h' d b u : Expr}

variable (I P) in
/-- Where `e` is defined at `A`, `h` is defined at `B` and `e = r h / q ^ j`. -/
def EqualValuesUpToPowerQuotient (A B : String → 𝕜) (q r : 𝕜) (j : ℤ) (e h : Expr) : Prop :=
  DefinedWithPowers I P A e → DefinedWithPowers I P B h ∧ evalWithPowers I P A e = r * evalWithPowers I P B h * (q ^ j)⁻¹

/-- `1 + δ² x²`. -/
def oneAddSquareOfScaledVariable (δe : Expr) (x : String) : Expr :=
  .app2 .add (.int 1) (.app2 .mul (.pow δe (.int 2)) (.pow (.var x) (.int 2)))

theorem EqualValuesUpToFactor.congr {w w' : 𝕜} (hw : w = w') (h₀ : EqualValuesUpToFactor I P w A B e h) : EqualValuesUpToFactor I P w' A B e h :=
  hw ▸ h₀

theorem EqualValuesUpToFactor.undefinedAtZerosOf {w : 𝕜} {es : List Expr} (h₀ : EqualValuesUpToFactor I P w A B e h) :
    EqualValuesUpToFactor I P w A B (Calculus.undefinedAtZerosOf e es) h := fun hd => by
  rw [evalWithPowers_excludedExpressionsNonzero]
  exact h₀ ((definedWithPowers_excludedExpressionsNonzero _ _ _ _ _).1 hd).1

theorem EqualValues.equalValuesUpToPowerQuotient (h₀ : EqualValues I P A B e h) : EqualValuesUpToPowerQuotient I P A B q 1 0 e h := fun hd => by
  simpa using ⟨(h₀ hd).1, (h₀ hd).2.symm⟩

variable (I P) in
/-- `u` is defined at `B` with the integer value `i`. -/
def HasIntegerValue (B : String → 𝕜) (u : Expr) (i : ℤ) : Prop :=
  DefinedWithPowers I P B u ∧ evalWithPowers I P B u = i

namespace HasIntegerValue

theorem lit (z : ℤ) : HasIntegerValue I P B (.int z) z := ⟨trivial, rfl⟩

theorem add (h₁ : HasIntegerValue I P B u i) (h₂ : HasIntegerValue I P B e j) : HasIntegerValue I P B (.app2 .add u e) (i + j) :=
  ⟨⟨h₁.1, h₂.1⟩, by simp only [evalWithPowers, h₁.2, h₂.2, Int.cast_add]⟩

theorem mul (h₁ : HasIntegerValue I P B u i) (h₂ : HasIntegerValue I P B e j) : HasIntegerValue I P B (.app2 .mul u e) (i * j) :=
  ⟨⟨h₁.1, h₂.1⟩, by simp only [evalWithPowers, h₁.2, h₂.2, Int.cast_mul]⟩

theorem half (K : PowerDerivativeLaws I P) (h₁ : HasIntegerValue I P B u j) (i : ℤ) (h : j = 2 * i) :
    HasIntegerValue I P B (.app2 .mul u (.pow (.int 2) (.int (-1)))) i := by
  refine ⟨⟨h₁.1, trivial, trivial, .inl ⟨rfl, -1, by simp [evalWithPowers], by simp [evalWithPowers]⟩⟩, ?_⟩
  simp only [evalWithPowers, h₁.2, h, Int.cast_neg, Int.cast_one, K.pow_neg_one, Int.cast_ofNat]
  push_cast
  field_simp

end HasIntegerValue

namespace EqualValuesUpToPowerQuotient

theorem undefinedAtZerosOf {es : List Expr} (h₁ : EqualValuesUpToPowerQuotient I P A B q r j e h) :
    EqualValuesUpToPowerQuotient I P A B q r j (Calculus.undefinedAtZerosOf e es) h := fun hd => by
  rw [evalWithPowers_excludedExpressionsNonzero]
  exact h₁ ((definedWithPowers_excludedExpressionsNonzero _ _ _ _ _).1 hd).1

theorem mul (hq : q ≠ 0) (h₁ : EqualValuesUpToPowerQuotient I P A B q r j e h) (h₂ : EqualValuesUpToPowerQuotient I P A B q r' j' e' h') :
    EqualValuesUpToPowerQuotient I P A B q (r * r') (j + j') (.app2 .mul e e') (.app2 .mul h h') := fun hd => by
  obtain ⟨d₁, e₁⟩ := h₁ hd.1
  obtain ⟨d₂, e₂⟩ := h₂ hd.2
  refine ⟨⟨d₁, d₂⟩, ?_⟩
  simp only [evalWithPowers, e₁, e₂, zpow_add₀ hq, mul_inv]
  ring

/-- A factor that is a power of `q`. -/
theorem mul_power_left (hq : q ≠ 0) (h₁ : DefinedWithPowers I P A e → evalWithPowers I P A e = (q ^ j)⁻¹)
    (h₂ : EqualValuesUpToPowerQuotient I P A B q r j' e' h') : EqualValuesUpToPowerQuotient I P A B q r (j + j') (.app2 .mul e e') h' :=
  fun hd => by
  obtain ⟨d₂, e₂⟩ := h₂ hd.2
  refine ⟨d₂, ?_⟩
  simp only [evalWithPowers, h₁ hd.1, e₂, zpow_add₀ hq, mul_inv]
  ring

/-- An integer power. -/
theorem pow (K : PowerDerivativeLaws I P) (h₁ : EqualValuesUpToPowerQuotient I P A B q r j e h) (hp : A p = i) (hB : B p = A p) :
    EqualValuesUpToPowerQuotient I P A B q (r ^ i) (j * i) (.pow e (.var p)) (.pow h (.var p)) := fun hd => by
  obtain ⟨h0, ev⟩ : evalWithPowers I P A e ≠ 0 ∧ evalWithPowers I P A (.pow e (.var p)) = evalWithPowers I P A e ^ i := by
    obtain ⟨-, -, h | h⟩ := hd
    · exact absurd h.1 (by simp [Expr.closed])
    · refine ⟨K.ne_zero _ _ h, ?_⟩
      rw [show evalWithPowers I P A (.pow e (.var p)) = P.pow (evalWithPowers I P A e) (A p) from rfl, hp, K.pow_int]
  obtain ⟨d₁, e₁⟩ := h₁ hd.1
  rw [e₁] at h0 ev
  have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul h0)
  refine ⟨⟨d₁, trivial, .inr ?_⟩, ?_⟩
  · rw [show evalWithPowers I P B (.var p) = B p from rfl, hB, hp]
    exact K.int_defined _ _ h2
  · rw [ev, show evalWithPowers I P B (.pow h (.var p)) = P.pow (evalWithPowers I P B h) (B p) from rfl, hB, hp,
      K.pow_int, mul_zpow, mul_zpow, inv_zpow, zpow_mul]

/-- A sum of two terms with the same power of `q`. -/
theorem add (h₁ : EqualValuesUpToPowerQuotient I P A B q 1 j e h) (h₂ : EqualValuesUpToPowerQuotient I P A B q 1 j' e' h') (hj : j' = j) :
    EqualValuesUpToPowerQuotient I P A B q 1 j (.app2 .add e e') (.app2 .add h h') := fun hd => by
  subst hj
  obtain ⟨d₁, e₁⟩ := h₁ hd.1
  obtain ⟨d₂, e₂⟩ := h₂ hd.2
  refine ⟨⟨d₁, d₂⟩, ?_⟩
  simp only [evalWithPowers, e₁, e₂]
  ring

/-- A sum of three terms, written backwards. -/
theorem add_three_reversed {e₃ h₃ : Expr} {j₃ : ℤ} (h₁ : EqualValuesUpToPowerQuotient I P A B q 1 j e h)
    (h₂ : EqualValuesUpToPowerQuotient I P A B q 1 j' e' h') (h₃' : EqualValuesUpToPowerQuotient I P A B q 1 j₃ e₃ h₃) (hj : j' = j)
    (hj₃ : j₃ = j) : EqualValuesUpToPowerQuotient I P A B q 1 j (.app2 .add (.app2 .add e e') e₃)
      (.app2 .add (.app2 .add h₃ h') h) := fun hd => by
  subst hj hj₃
  obtain ⟨d₁, e₁⟩ := h₁ hd.1.1
  obtain ⟨d₂, e₂⟩ := h₂ hd.1.2
  obtain ⟨d₃, e₃⟩ := h₃' hd.2
  refine ⟨⟨⟨d₃, d₂⟩, d₁⟩, ?_⟩
  simp only [evalWithPowers, e₁, e₂, e₃]
  ring

/-- `h / q ^ j = h q ^ i / q ^ (j + i)`. -/
theorem mul_pow_raising_quotient_exponent (K : PowerDerivativeLaws I P) (hq : q ≠ 0) (hQ : DefinedWithPowers I P B R ∧ evalWithPowers I P B R = q)
    (h₁ : EqualValuesUpToPowerQuotient I P A B q r j e h) (hu : HasIntegerValue I P B u i) :
    EqualValuesUpToPowerQuotient I P A B q r (j + i) e (.app2 .mul h (.pow R u)) := fun hd => by
  obtain ⟨d₁, e₁⟩ := h₁ hd
  have h2 := zpow_ne_zero i hq
  refine ⟨⟨d₁, hQ.1, hu.1, .inr ?_⟩, ?_⟩
  · rw [hQ.2, hu.2]
    exact K.int_defined _ _ hq
  · rw [e₁, show evalWithPowers I P B (.app2 .mul h (.pow R u)) =
      evalWithPowers I P B h * P.pow (evalWithPowers I P B R) (evalWithPowers I P B u) from rfl, hQ.2, hu.2, K.pow_int,
      zpow_add₀ hq]
    field_simp

/-- A factor on the right that is a power of `q`. -/
theorem mul_power_right (hq : q ≠ 0) (h₁ : DefinedWithPowers I P A e → evalWithPowers I P A e = (q ^ j)⁻¹)
    (h₂ : EqualValuesUpToPowerQuotient I P A B q r j' e' h') : EqualValuesUpToPowerQuotient I P A B q r (j' + j) (.app2 .mul e' e) h' :=
  fun hd => by
  obtain ⟨d₂, e₂⟩ := h₂ hd.1
  refine ⟨d₂, ?_⟩
  simp only [evalWithPowers, h₁ hd.2, e₂, zpow_add₀ hq, mul_inv]
  ring

/-- The power of `q` in the denominator: `h / (1 + δ² y²) ^ u` with `u = j + 1`. -/
theorem equalValuesUpToFactor_div_pow (K : PowerDerivativeLaws I P) (hq : q ≠ 0)
    (hQ : DefinedWithPowers I P B R ∧ evalWithPowers I P B R = q) (h₁ : EqualValuesUpToPowerQuotient I P A B q r j e h)
    (hu : HasIntegerValue I P B u j') (hj : j' = j + 1) :
    EqualValuesUpToFactor I P (r * q) A B e (.app2 .mul h (.pow (.pow R u) (.int (-1)))) := fun hd => by
  subst hj
  obtain ⟨d₁, e₁⟩ := h₁ hd
  have h2 := zpow_ne_zero (j + 1) hq
  have ev : evalWithPowers I P B (.pow R u) = q ^ (j + 1) := by
    rw [show evalWithPowers I P B (.pow R u) = P.pow (evalWithPowers I P B R) (evalWithPowers I P B u) from rfl, hQ.2, hu.2,
      K.pow_int]
  refine ⟨⟨d₁, ⟨hQ.1, hu.1, .inr ?_⟩, trivial, .inl ⟨rfl, -1, by simp [evalWithPowers], fun _ => ev ▸ h2⟩⟩,
    ?_⟩
  · rw [hQ.2, hu.2]
    exact K.int_defined _ _ hq
  · rw [e₁, show evalWithPowers I P B (.app2 .mul h (.pow (.pow R u) (.int (-1)))) =
      evalWithPowers I P B h * P.pow (evalWithPowers I P B (.pow R u)) ((-1 : ℤ) : 𝕜) from rfl, ev, Int.cast_neg,
      Int.cast_one, K.pow_neg_one, zpow_add_one₀ hq]
    have := zpow_ne_zero j hq
    field_simp

/-- `h / (1 + δ² y²)`, if no other power of `q` occurs. -/
theorem equalValuesUpToFactor_div_base (K : PowerDerivativeLaws I P) (hq : q ≠ 0)
    (hQ : DefinedWithPowers I P B R ∧ evalWithPowers I P B R = q) (h₁ : EqualValuesUpToPowerQuotient I P A B q r j e h) (hj : j = 0) :
    EqualValuesUpToFactor I P (r * q) A B e (.app2 .mul h (.pow R (.int (-1)))) := fun hd => by
  obtain ⟨d₁, e₁⟩ := h₁ hd
  refine ⟨⟨d₁, hQ.1, trivial, .inl ⟨rfl, -1, by simp [evalWithPowers], fun _ => hQ.2 ▸ hq⟩⟩, ?_⟩
  rw [e₁, hj, show evalWithPowers I P B (.app2 .mul h (.pow R (.int (-1)))) =
    evalWithPowers I P B h * P.pow (evalWithPowers I P B R) ((-1 : ℤ) : 𝕜) from rfl, hQ.2, Int.cast_neg,
    Int.cast_one, K.pow_neg_one, zpow_zero]
  field_simp

/-- `(1 + δ² y²) ^ u · h` with `u = - j - 1`. -/
theorem equalValuesUpToFactor_pow_mul (K : PowerDerivativeLaws I P) (hq : q ≠ 0)
    (hQ : DefinedWithPowers I P B R ∧ evalWithPowers I P B R = q) (h₁ : EqualValuesUpToPowerQuotient I P A B q r j e h)
    (hu : HasIntegerValue I P B u j') (hj : j' = -j - 1) :
    EqualValuesUpToFactor I P (r * q) A B e (.app2 .mul (.pow R u) h) := fun hd => by
  subst hj
  obtain ⟨d₁, e₁⟩ := h₁ hd
  refine ⟨⟨⟨hQ.1, hu.1, .inr ?_⟩, d₁⟩, ?_⟩
  · rw [hQ.2, hu.2]
    exact K.int_defined _ _ hq
  · rw [e₁, show evalWithPowers I P B (.app2 .mul (.pow R u) h) =
      P.pow (evalWithPowers I P B R) (evalWithPowers I P B u) * evalWithPowers I P B h from rfl, hQ.2, hu.2, K.pow_int,
      zpow_sub_one₀ hq, zpow_neg]
    field_simp

/-- `1 / e` with one power of `q` in `e`. -/
theorem equalValuesUpToFactor_inv (K : PowerDerivativeLaws I P) (hq : q ≠ 0) (h₁ : EqualValuesUpToPowerQuotient I P A B q 1 1 e h) :
    EqualValuesUpToFactor I P (1 * q) A B (.app2 .mul (.int 1) (.pow e (.int (-1))))
      (.app2 .mul (.int 1) (.pow h (.int (-1)))) := fun hd => by
  obtain ⟨-, hd, -, h0⟩ := hd
  obtain ⟨d₁, e₁⟩ := h₁ hd
  have ne : evalWithPowers I P A e ≠ 0 := by
    obtain ⟨-, z, hz, h0⟩ | h0 := h0
    · obtain rfl : z = -1 := by
        have := (I.toInt?_eq _ _).1 hz
        exact Int.cast_injective (α := 𝕜) (this.symm.trans rfl)
      exact h0 (by decide)
    · exact K.ne_zero _ _ h0
  rw [e₁, one_mul] at ne
  have h2 := left_ne_zero_of_mul ne
  refine ⟨⟨trivial, d₁, trivial, .inl ⟨rfl, -1, by simp [evalWithPowers], fun _ => h2⟩⟩, ?_⟩
  simp only [evalWithPowers, e₁, Int.cast_neg, Int.cast_one, K.pow_neg_one, zpow_one]
  field_simp

end EqualValuesUpToPowerQuotient

namespace SubstitutedVariableValue

variable (S : SubstitutedVariableValue I P A B x δe δ t)
include S

theorem one_add_sq_mul_sq_defined_and_eq (K : PowerDerivativeLaws I P) (hq : q = 1 + t ^ 2) :
    DefinedWithPowers I P B (oneAddSquareOfScaledVariable δe x) ∧ evalWithPowers I P B (oneAddSquareOfScaledVariable δe x) = q := by
  refine ⟨⟨trivial, definedWithPowers_square S.scale.1, definedWithPowers_square trivial⟩, ?_⟩
  simp only [oneAddSquareOfScaledVariable, evalWithPowers, S.scale.2, Int.cast_ofNat, K.pow_two, Int.cast_one, hq, ← S.y]
  ring

theorem hasIntegerValue_variable (hm : A m = i) (hx : m ≠ x) : HasIntegerValue I P B (.var m) i :=
  ⟨trivial, (S.off m hx).trans hm⟩

theorem variable_value_ne_zero (ht : t ≠ 0) : B x ≠ 0 := right_ne_zero_of_mul (S.y ▸ ht)

/-- `y ^ i` for an integer parameter. -/
theorem evalWithPowers_variable_pow (K : PowerDerivativeLaws I P) (hm : A m = i) (hx : m ≠ x) (ht : t ≠ 0) :
    DefinedWithPowers I P B (.pow (.var x) (.var m)) ∧
      t ^ i = δ ^ i * evalWithPowers I P B (.pow (.var x) (.var m)) := by
  have := S.pow_of_integer_exponent K (R := .var x) (d := .var m) ⟨trivial, rfl⟩ (S.variable_value_ne_zero ht)
    ⟨trivial, (S.off m hx).trans hm⟩
  exact ⟨this.1, by rw [this.2, ← S.y, mul_zpow]; rfl⟩

/-- `T(φ) ^ m = δ ^ m y ^ m`. -/
theorem trig_pow_up_to_power_quotient (K : PowerDerivativeLaws I P) (hT : evalWithPowers I P A e = t) (hm : A m = i) (hx : m ≠ x) :
    EqualValuesUpToPowerQuotient I P A B q (δ ^ i) 0 (.pow e (.var m)) (.pow (.var x) (.var m)) := fun hd => by
  obtain ⟨h0, ev⟩ := S.evalWithPowers_pow_integer_parameter K hm hd
  rw [hT] at h0 ev
  obtain ⟨d₁, e₁⟩ := S.evalWithPowers_variable_pow K hm hx h0
  exact ⟨d₁, by rw [ev, e₁]; simp⟩

/-- `sin ^ m = δ ^ m y ^ m / q ^ i` for `m = 2 i`. -/
theorem sin_even_pow_up_to_power_quotient (K : PowerDerivativeLaws I P) (hc : c ^ 2 = q⁻¹) (hs : evalWithPowers I P A e = t * c)
    (hm : A m = ((2 * i : ℤ) : 𝕜)) (hx : m ≠ x) :
    EqualValuesUpToPowerQuotient I P A B q (δ ^ (2 * i)) i (.pow e (.var m)) (.pow (.var x) (.var m)) := fun hd => by
  obtain ⟨h0, ev⟩ := S.evalWithPowers_pow_integer_parameter K hm hd
  rw [hs] at h0 ev
  obtain ⟨d₁, e₁⟩ := S.evalWithPowers_variable_pow K hm hx (left_ne_zero_of_mul h0)
  refine ⟨d₁, ?_⟩
  rw [ev, mul_zpow, e₁, zpow_mul c, ← inv_zpow, ← hc]
  norm_cast

omit S in
/-- `cos ^ m = 1 / q ^ i` for `m = 2 i`. -/
theorem cos_even_pow_eq_inv_zpow (S : SubstitutedVariableValue I P A B x δe δ t) (K : PowerDerivativeLaws I P) (hc : c ^ 2 = q⁻¹)
    (hC : evalWithPowers I P A e = c) (hm : A m = ((2 * i : ℤ) : 𝕜))
    (hd : DefinedWithPowers I P A (.pow e (.var m))) : evalWithPowers I P A (.pow e (.var m)) = (q ^ i)⁻¹ := by
  rw [(S.evalWithPowers_pow_integer_parameter K hm hd).2, hC, zpow_mul, ← inv_zpow, ← hc]
  norm_cast

/-- `d + b sin² = (d + (d + b) δ² y²) / q`. -/
theorem add_mul_sin_sq_up_to_power_quotient (K : PowerDerivativeLaws I P) (hq : q = 1 + t ^ 2) (hq0 : q ≠ 0) (hc : c ^ 2 = q⁻¹)
    (hs : evalWithPowers I P A e = t * c) (hd : EqualValues I P A B d d) (hb : EqualValues I P A B b b) :
    EqualValuesUpToPowerQuotient I P A B q 1 1 (.app2 .add d (.app2 .mul b (.pow e (.int 2))))
      (.app2 .add d (.app2 .mul (.app2 .mul (.app2 .add d b) (.pow δe (.int 2)))
        (.pow (.var x) (.int 2)))) := fun h => by
  obtain ⟨h₁, h₂⟩ := hd h.1
  obtain ⟨h₃, h₄⟩ := hb h.2.1
  refine ⟨⟨h₁, ⟨⟨h₁, h₃⟩, definedWithPowers_square S.scale.1⟩, definedWithPowers_square trivial⟩, ?_⟩
  simp only [evalWithPowers, S.scale.2, Int.cast_ofNat, K.pow_two, h₂, h₄, hs, mul_pow, hc, zpow_one]
  rw [show evalWithPowers I P A d + (evalWithPowers I P A d + evalWithPowers I P A b) * δ ^ 2 * B x ^ 2 =
    evalWithPowers I P A d * (1 + (δ * B x) ^ 2) + evalWithPowers I P A b * (δ * B x) ^ 2 by ring, S.y, ← hq]
  field_simp

/-- `d + b sin⁴ = ((d + 2 d δ² y²) + (d + b) δ⁴ y⁴) / q²`. -/
theorem add_mul_sin_fourth_up_to_power_quotient (K : PowerDerivativeLaws I P) (hq : q = 1 + t ^ 2) (hq0 : q ≠ 0) (hc : c ^ 2 = q⁻¹)
    (hs : evalWithPowers I P A e = t * c) (hd : EqualValues I P A B d d) (hb : EqualValues I P A B b b) :
    EqualValuesUpToPowerQuotient I P A B q 1 2 (.app2 .add d (.app2 .mul b (.pow e (.int 4))))
      (.app2 .add (.app2 .add d (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) d)
        (.pow δe (.int 2))) (.pow (.var x) (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .add d b)
        (.pow δe (.int 4))) (.pow (.var x) (.int 4)))) := fun h => by
  obtain ⟨h₁, h₂⟩ := hd h.1
  obtain ⟨h₃, h₄⟩ := hb h.2.1
  have p4 : ∀ u : 𝕜, P.pow u 4 = u ^ 4 := fun u => by simpa using K.pow_int u 4
  refine ⟨⟨⟨h₁, ⟨⟨trivial, h₁⟩, definedWithPowers_square S.scale.1⟩, definedWithPowers_square trivial⟩,
    ⟨⟨h₁, h₃⟩, definedWithPowers_int_pow S.scale.1 4⟩, definedWithPowers_int_pow (e := .var x) trivial 4⟩, ?_⟩
  simp only [evalWithPowers, S.scale.2, Int.cast_ofNat, K.pow_two, p4, h₂, h₄, hs, mul_pow,
    show c ^ 4 = (c ^ 2) ^ 2 by ring, hc]
  generalize evalWithPowers I P A d = D, evalWithPowers I P A b = E
  rw [show D + 2 * D * δ ^ 2 * B x ^ 2 + (D + E) * δ ^ 4 * B x ^ 4 =
    D * (1 + (δ * B x) ^ 2) ^ 2 + E * (δ * B x) ^ 4 by ring, S.y, ← hq,
    show q ^ (2 : ℤ) = q ^ 2 from mod_cast rfl]
  field_simp

/-- `d + b sin⁴ = (d (1 + δ² y²)² + b δ⁴ y⁴) / q²`. -/
theorem add_mul_sin_fourth_up_to_power_quotient_unexpanded (K : PowerDerivativeLaws I P) (hq : q = 1 + t ^ 2) (hq0 : q ≠ 0) (hc : c ^ 2 = q⁻¹)
    (hs : evalWithPowers I P A e = t * c) (hd : EqualValues I P A B d d) (hb : EqualValues I P A B b b) :
    EqualValuesUpToPowerQuotient I P A B q 1 2 (.app2 .add d (.app2 .mul b (.pow e (.int 4))))
      (.app2 .add (.app2 .mul d (.pow (oneAddSquareOfScaledVariable δe x) (.int 2))) (.app2 .mul (.app2 .mul b
        (.pow δe (.int 4))) (.pow (.var x) (.int 4)))) := fun h => by
  obtain ⟨h₁, h₂⟩ := hd h.1
  obtain ⟨h₃, h₄⟩ := hb h.2.1
  obtain ⟨q₁, q₂⟩ := S.one_add_sq_mul_sq_defined_and_eq K hq
  have p4 : ∀ u : 𝕜, P.pow u 4 = u ^ 4 := fun u => by simpa using K.pow_int u 4
  refine ⟨⟨⟨h₁, definedWithPowers_square q₁⟩, ⟨h₃, definedWithPowers_int_pow S.scale.1 4⟩,
    definedWithPowers_int_pow (e := .var x) trivial 4⟩, ?_⟩
  simp only [evalWithPowers, S.scale.2, Int.cast_ofNat, K.pow_two, p4, h₂, h₄, hs, mul_pow,
    show c ^ 4 = (c ^ 2) ^ 2 by ring, hc, q₂]
  generalize evalWithPowers I P A d = D, evalWithPowers I P A b = E
  rw [show D * q ^ 2 + E * δ ^ 4 * B x ^ 4 = D * q ^ 2 + E * (δ * B x) ^ 4 by ring, S.y,
    show q ^ (2 : ℤ) = q ^ 2 from mod_cast rfl]
  field_simp

/-- A coefficient takes up the factor `δ ^ p`. -/
theorem coefficient (K : PowerDerivativeLaws I P) (hb : EqualValues I P A B b b) (hp : A p = i) (hx : p ≠ x)
    (h₁ : EqualValuesUpToPowerQuotient I P A B q (δ ^ i) j e h) :
    EqualValuesUpToPowerQuotient I P A B q 1 j (.app2 .mul b e) (.app2 .mul (.app2 .mul b (.pow δe (.var p))) h) :=
  fun hd => by
  obtain ⟨d₁, e₁⟩ := h₁ hd.2
  obtain ⟨d₂, e₂⟩ := hb hd.1
  have hδ := S.pow_of_integer_exponent K (R := δe) (d := .var p) S.scale S.δ_ne (S.hasIntegerValue_variable hp hx)
  refine ⟨⟨⟨d₂, hδ.1⟩, d₁⟩, ?_⟩
  rw [show evalWithPowers I P B (.app2 .mul (.app2 .mul b (.pow δe (.var p))) h) =
    evalWithPowers I P B b * evalWithPowers I P B (.pow δe (.var p)) * evalWithPowers I P B h from rfl, hδ.2, e₂]
  simp only [evalWithPowers, e₁]
  ring

/-- `(1 + δ² y²) ^ (n / 2) = q ^ i` for `n = 2 i`. -/
theorem evalWithPowers_one_add_sq_pow_half (K : PowerDerivativeLaws I P) (hq : q = 1 + t ^ 2) (hq0 : q ≠ 0)
    (hn : A n = ((2 * i : ℤ) : 𝕜)) (hx : n ≠ x) :
    DefinedWithPowers I P B (.pow (oneAddSquareOfScaledVariable δe x) (.app2 .mul (.var n) (.pow (.int 2) (.int (-1))))) ∧
      evalWithPowers I P B (.pow (oneAddSquareOfScaledVariable δe x) (.app2 .mul (.var n) (.pow (.int 2) (.int (-1))))) =
        q ^ i :=
  S.pow_of_integer_exponent K (S.one_add_sq_mul_sq_defined_and_eq K hq) hq0 ⟨⟨trivial, trivial, trivial, .inl ⟨rfl, -1, by simp [evalWithPowers],
    by simp [evalWithPowers]⟩⟩, by
    simp only [evalWithPowers, S.off n hx, hn, Int.cast_neg, Int.cast_one, K.pow_neg_one, Int.cast_ofNat]
    push_cast
    field_simp⟩

/-- `d + b sin ^ n = (d q ^ i + b δ ^ n y ^ n) / q ^ i` for `n = 2 i`. -/
theorem add_mul_sin_even_pow_up_to_power_quotient (K : PowerDerivativeLaws I P) (hq : q = 1 + t ^ 2) (hq0 : q ≠ 0) (hc : c ^ 2 = q⁻¹)
    (hs : evalWithPowers I P A e = t * c) (hn : A n = ((2 * i : ℤ) : 𝕜)) (hx : n ≠ x)
    (hd : EqualValues I P A B d d) (hb : EqualValues I P A B b b) :
    EqualValuesUpToPowerQuotient I P A B q 1 i (.app2 .add d (.app2 .mul b (.pow e (.var n))))
      (.app2 .add (.app2 .mul d (.pow (oneAddSquareOfScaledVariable δe x)
        (.app2 .mul (.var n) (.pow (.int 2) (.int (-1)))))) (.app2 .mul (.app2 .mul b
        (.pow δe (.var n))) (.pow (.var x) (.var n)))) := fun h => by
  obtain ⟨h₁, h₂⟩ := hd h.1
  obtain ⟨h₃, h₄⟩ := hb h.2.1
  obtain ⟨h0, ev⟩ := S.evalWithPowers_pow_integer_parameter K hn h.2.2
  rw [hs] at h0 ev
  obtain ⟨d₁, e₁⟩ := S.evalWithPowers_variable_pow K hn hx (left_ne_zero_of_mul h0)
  obtain ⟨q₁, q₂⟩ := S.evalWithPowers_one_add_sq_pow_half K hq hq0 hn hx
  have hδ := S.pow_of_integer_exponent K (R := δe) (d := .var n) S.scale S.δ_ne ⟨trivial, (S.off n hx).trans hn⟩
  have hqi := zpow_ne_zero i hq0
  refine ⟨⟨⟨h₁, q₁⟩, ⟨h₃, hδ.1⟩, d₁⟩, ?_⟩
  rw [show ∀ X Y Z W V, evalWithPowers I P B (.app2 .add (.app2 .mul X Y) (.app2 .mul (.app2 .mul Z W) V))
    = evalWithPowers I P B X * evalWithPowers I P B Y + evalWithPowers I P B Z * evalWithPowers I P B W * evalWithPowers I P B V from
    fun _ _ _ _ _ => rfl, show evalWithPowers I P A (.app2 .add d (.app2 .mul b (.pow e (.var n)))) =
    evalWithPowers I P A d + evalWithPowers I P A b * evalWithPowers I P A (.pow e (.var n)) from rfl, ev, hδ.2, q₂, h₂, h₄,
    mul_assoc _ (δ ^ (2 * i)), ← e₁, mul_zpow, zpow_mul c]
  have : (c ^ (2 : ℤ)) ^ i = (q ^ i)⁻¹ := by
    rw [← inv_zpow, ← hc]
    norm_cast
  rw [this]
  field_simp

/-- The same with the terms in the other order. -/
theorem add_mul_sin_even_pow_up_to_power_quotient_reversed (K : PowerDerivativeLaws I P) (hq : q = 1 + t ^ 2) (hq0 : q ≠ 0) (hc : c ^ 2 = q⁻¹)
    (hs : evalWithPowers I P A e = t * c) (hn : A n = ((2 * i : ℤ) : 𝕜)) (hx : n ≠ x)
    (hd : EqualValues I P A B d d) (hb : EqualValues I P A B b b) :
    EqualValuesUpToPowerQuotient I P A B q 1 i (.app2 .add d (.app2 .mul b (.pow e (.var n))))
      (.app2 .add (.app2 .mul (.app2 .mul b (.pow δe (.var n))) (.pow (.var x) (.var n)))
        (.app2 .mul d (.pow (oneAddSquareOfScaledVariable δe x)
          (.app2 .mul (.var n) (.pow (.int 2) (.int (-1))))))) := fun h => by
  obtain ⟨d₁, e₁⟩ := S.add_mul_sin_even_pow_up_to_power_quotient K hq hq0 hc hs hn hx hd hb h
  exact ⟨⟨d₁.2, d₁.1⟩, by rw [e₁]; simp only [evalWithPowers]; ring⟩

/-- `sec ^ n = (1 + δ² y²) ^ u` for an even `n` and `u = n / 2`. -/
theorem sec_even_pow_eq_one_add_sq_pow (K : PowerDerivativeLaws I P) (hq : q = 1 + t ^ 2) (hq0 : q ≠ 0) (hc : c ^ 2 = q⁻¹)
    (hC : evalWithPowers I P A e = c⁻¹) (hn : A n = ((2 * i : ℤ) : 𝕜)) (hu : HasIntegerValue I P B u j)
    (hj : j = i) : EqualValues I P A B (.pow e (.var n)) (.pow (oneAddSquareOfScaledVariable δe x) u) := fun h => by
  subst hj
  obtain ⟨q₁, q₂⟩ := S.pow_of_integer_exponent K (S.one_add_sq_mul_sq_defined_and_eq K hq) hq0 hu
  refine ⟨q₁, ?_⟩
  rw [q₂, (S.evalWithPowers_pow_integer_parameter K hn h).2, hC, zpow_mul, show (c⁻¹ : 𝕜) ^ (2 : ℤ) = (c ^ 2)⁻¹ by
    rw [← inv_pow]
    norm_cast, hc, inv_inv]

/-- `d + b sec² = (d + b) + b δ² y²`. -/
theorem add_mul_sec_sq_eq_quadratic (K : PowerDerivativeLaws I P) (hq : q = 1 + t ^ 2) (hc : c ^ 2 = q⁻¹)
    (hC : evalWithPowers I P A e = c⁻¹) (hd : EqualValues I P A B d d) (hb : EqualValues I P A B b b) :
    EqualValues I P A B (.app2 .add d (.app2 .mul b (.pow e (.int 2)))) (.app2 .add (.app2 .add d b)
      (.app2 .mul (.app2 .mul b (.pow δe (.int 2))) (.pow (.var x) (.int 2)))) := fun h => by
  obtain ⟨h₁, h₂⟩ := hd h.1
  obtain ⟨h₃, h₄⟩ := hb h.2.1
  refine ⟨⟨⟨h₁, h₃⟩, ⟨h₃, definedWithPowers_square S.scale.1⟩, definedWithPowers_square trivial⟩, ?_⟩
  simp only [evalWithPowers, S.scale.2, Int.cast_ofNat, K.pow_two, h₂, h₄, hC, inv_pow, hc, inv_inv, hq]
  rw [← S.y]
  ring

/-- `(b sec²) ^ p = b sec² · (b + b δ² y²) ^ (p - 1)`. -/
theorem mul_sec_sq_pow_eq_quadratic_pow {b : String} (K : PowerDerivativeLaws I P) (hq : q = 1 + t ^ 2) (hc : c ^ 2 = q⁻¹)
    (hC : evalWithPowers I P A e = c⁻¹) (hb : b ≠ x) (hp : p ≠ x) :
    EqualValuesUpToFactor I P (A b * q) A B (.pow (.app2 .mul (.var b) (.pow e (.int 2))) (.var p))
      (.pow (.app2 .add (.var b) (.app2 .mul (.app2 .mul (.var b) (.pow δe (.int 2)))
        (.pow (.var x) (.int 2)))) (.app2 .add (.var p) (.app2 .mul (.int (-1)) (.int 1)))) :=
  fun h => by
  obtain ⟨-, -, h | h⟩ := h
  · exact absurd h.1 (by simp [Expr.closed])
  have e₁ : evalWithPowers I P A (.app2 .mul (.var b) (.pow e (.int 2))) = A b * q := by
    simp only [evalWithPowers, Int.cast_ofNat, K.pow_two, hC, inv_pow, hc, inv_inv]
  have e₂ : evalWithPowers I P B (.app2 .add (.var b) (.app2 .mul (.app2 .mul (.var b)
      (.pow δe (.int 2))) (.pow (.var x) (.int 2)))) = A b * q := by
    simp only [evalWithPowers, Int.cast_ofNat, K.pow_two, S.scale.2, S.off b hb, hq, ← S.y]
    ring
  have e₃ : evalWithPowers I P B (.app2 .add (.var p) (.app2 .mul (.int (-1)) (.int 1))) =
      A p + ((-1 : ℤ) : 𝕜) := by
    simp only [evalWithPowers, S.off p hp]
    push_cast
    ring
  rw [e₁] at h
  have h0 := K.ne_zero _ _ h
  refine ⟨⟨⟨trivial, ⟨trivial, definedWithPowers_square S.scale.1⟩, definedWithPowers_square trivial⟩,
    ⟨trivial, trivial, trivial⟩, .inr ?_⟩, ?_⟩
  · rw [e₂, e₃]
    exact K.shift_defined _ _ _ h
  · rw [show ∀ X Y E, evalWithPowers I P E (.pow X Y) = P.pow (evalWithPowers I P E X) (evalWithPowers I P E Y) from
      fun _ _ _ => rfl, show ∀ X Y, evalWithPowers I P B (.pow X Y) = P.pow (evalWithPowers I P B X) (evalWithPowers I P B Y)
      from fun _ _ => rfl, e₁, e₂, e₃, K.pow_add_int _ _ _ h0, zpow_neg_one]
    exact (inv_mul_cancel_right₀ h0 _).symm

/-- `sec ^ m = q ^ i` for `m = 2 i`. -/
theorem sec_even_pow_eq_zpow (K : PowerDerivativeLaws I P) (hc : c ^ 2 = q⁻¹) (hC : evalWithPowers I P A e = c⁻¹)
    (hm : A m = ((2 * i : ℤ) : 𝕜)) (hd : DefinedWithPowers I P A (.pow e (.var m))) :
    evalWithPowers I P A (.pow e (.var m)) = (q ^ (-i))⁻¹ := by
  rw [(S.evalWithPowers_pow_integer_parameter K hm hd).2, hC, zpow_mul, show (c⁻¹ : 𝕜) ^ (2 : ℤ) = (c ^ 2)⁻¹ by
    rw [← inv_pow]
    norm_cast, hc, inv_inv, zpow_neg, inv_inv]

end SubstitutedVariableValue

/-- `n₂ = 2 n` for `n = 2 i`. -/
theorem eq_two_mul_even_of_condition {n₂ : String} (hk : ConditionHoldsWithPowers I P env (.eq (.var n₂) (.app2 .mul (.int 2) (.var n))))
    (hn : env n = ((2 * i : ℤ) : 𝕜)) : env n₂ = ((2 * (2 * i) : ℤ) : 𝕜) := by
  rw [show env n₂ = evalWithPowers I P env (.app2 .mul (.int 2) (.var n)) from hk.2.2]
  simp only [evalWithPowers, hn]
  push_cast
  ring

/-! ### The rules with tan and cot -/

/-- A rule holds if `T(φ)` is defined wherever `F` is, and `F` carries `r (1 + T(φ)²)`. -/
theorem TrigSubstitutionFrame.exists_strict_deriv_and_equalValues_of_quadratic_derivative {o : UnaryOperation} {T C : 𝕜 → 𝕜} {D : 𝕜 → Prop} {σ : 𝕜}
    (fr : TrigSubstitutionFrame I P env x N φ δe κe a k δ κ) (r : 𝕜)
    (hS : HasQuadraticDerivativeOn T D σ 1) (hκ : κ * σ * k = δ * r) (hD : ∀ u, C u ≠ 0 → D u)
    (hd : ∀ E e, DefinedWithPowers I P E e → D (evalWithPowers I P E e) → DefinedWithPowers I P E (.app1 o e))
    (h : ∀ v, DefinedWithPowers I P (Function.update env x v) F → C (a + k * v) ≠ 0 ∧
      (SubstitutedVariableValue I P (Function.update env x v) (Function.update env x (δ⁻¹ * T (a + k * v))) x δe δ
        (T (a + k * v)) → evalWithPowers I P (Function.update env x v) φ = a + k * v →
        1 + T (a + k * v) ^ 2 ≠ 0 →
        EqualValuesUpToFactor I P (r * (1 + T (a + k * v) ^ 2)) (Function.update env x v)
          (Function.update env x (δ⁻¹ * T (a + k * v))) F H)) (v : 𝕜)
    (hF : DefinedWithPowers I P (Function.update env x v) F) : ∃ τ, HasStrictDerivAt T τ (a + k * v) ∧
      IsOpenMapAt T (a + k * v) ∧ DefinedWithPowers I P (Function.update env x v) (.app1 o φ) ∧
      EqualValuesUpToFactor I P (κ * (τ * (k * δ⁻¹))) (Function.update env x v)
        (Function.update env x (δ⁻¹ * T (a + k * v))) F H := by
  obtain ⟨hc, hc'⟩ := h v hF
  have hc := hD _ hc
  have hφ := fr.arg _ (.update v)
  rw [Function.update_self] at hφ
  refine ⟨_, hS.deriv _ hc, hS.isOpenMapAt_of_mem_domain hc, hd _ _ hφ.1 (hφ.2 ▸ hc), ?_⟩
  have : κ * (σ * (1 + 1 * T (a + k * v) ^ 2) * (k * δ⁻¹)) = r * (1 + T (a + k * v) ^ 2) := by
    rw [show κ * (σ * (1 + 1 * T (a + k * v) ^ 2) * (k * δ⁻¹)) =
      κ * σ * k * (1 + T (a + k * v) ^ 2) * δ⁻¹ by ring, hκ]
    have := fr.δ_ne
    field_simp
  rw [this]
  refine hc' (fr.substitutedVariableValue v _) hφ.2 ?_
  have := right_ne_zero_of_mul (hS.ne _ hc)
  rwa [one_mul] at this

/-- `substitutionHoldsForAllExponents_const_mul_apply_linear` for `g = T(φ) / δ`, away from the zeros of `C(φ)`. -/
theorem substitution_holds_away_from_zeros_of_cofactor {o o₁ : UnaryOperation} {T C C' : 𝕜 → 𝕜} {σ α β : 𝕜} {cs : List Condition} (K : PowerDerivativeLaws I P)
    (hT : ∀ E e, evalWithPowers I P E (.app1 o e) = T (evalWithPowers I P E e)) (S : HasCofactorDerivative C C' σ α β)
    (h0 : ∀ u, C u = 0 → C' u ≠ 0) (hC : ∀ E e, evalWithPowers I P E (.app1 o₁ e) = C (evalWithPowers I P E e))
    (hD : ∀ E e, DefinedWithPowers I P E e → DefinedWithPowers I P E (.app1 o₁ e)) (hNx : N ≠ x)
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → ∃ a k δ κ : 𝕜,
      TrigSubstitutionFrame I P env x N φ δe κe a k δ κ ∧
      ∀ v, DefinedWithPowers I P (Function.update env x v) (undefinedAtZerosOf F [.app1 o₁ φ]) →
        ∃ τ, HasStrictDerivAt T τ (a + k * v) ∧ IsOpenMapAt T (a + k * v) ∧
          DefinedWithPowers I P (Function.update env x v) (.app1 o φ) ∧
          EqualValuesUpToFactor I P (κ * (τ * (k * δ⁻¹))) (Function.update env x v)
            (Function.update env x (δ⁻¹ * T (a + k * v))) (undefinedAtZerosOf F [.app1 o₁ φ]) H) :
    ExcludedPointsAreIsolatedForAllExponents I P x cs F [.app1 o₁ φ] ∧
      SubstitutionHoldsForAllExponents I P x cs (undefinedAtZerosOf F [.app1 o₁ φ]) (.app2 .mul κe (.var N)) [(N, H)]
        [(N, .app2 .mul (.app1 o φ) (.pow δe (.int (-1))))] :=
  ⟨excludedPointsAreIsolatedForAllExponents_of_hasCofactorDerivative S h0 hC hD fun env hcs =>
      let ⟨a, k, δ, κ, fr, _⟩ := h env hcs
      ⟨a, k, δ, κ, fr⟩,
    substitutionHoldsForAllExponents_const_mul_apply_linear hT hNx fun env hcs =>
      let ⟨a, k, δ, κ, fr, h⟩ := h env hcs
      ⟨a, k, δ⁻¹, κ, fr.trig_function_over_delta K _, h⟩⟩

/-- `sec φ` is defined in `F`. -/
theorem TrigSubstitutionFrame.cos_ne_zero_of_sec_occurs (fr : TrigSubstitutionFrame I P env x N φ δe κe a k δ κ) (A : TrigAndExpLaws I) {v : 𝕜}
    (ho : (Expr.app1 .sec φ).occurs F = true)
    (hF : DefinedWithPowers I P (Function.update env x v) F) : I.cos (a + k * v) ≠ 0 := by
  have := A.sec_ne _ ((definedWithPowers_of_occurs rfl F ho).1 hF).2
  rwa [(fr.arg _ (.update v)).2, Function.update_self] at this

/-- `csc φ` is defined in `F`. -/
theorem TrigSubstitutionFrame.sin_ne_zero_of_csc_occurs (fr : TrigSubstitutionFrame I P env x N φ δe κe a k δ κ) (A : TrigAndExpLaws I) {v : 𝕜}
    (ho : (Expr.app1 .csc φ).occurs F = true)
    (hF : DefinedWithPowers I P (Function.update env x v) F) : I.sin (a + k * v) ≠ 0 := by
  have := A.csc_ne _ ((definedWithPowers_of_occurs rfl F ho).1 hF).2
  rwa [(fr.arg _ (.update v)).2, Function.update_self] at this

/-- An excluded value is not `0`. -/
theorem TrigSubstitutionFrame.apply_linear_ne_zero_of_excludedExpressionsNonzero {o₂ : UnaryOperation} {G : 𝕜 → 𝕜} (fr : TrigSubstitutionFrame I P env x N φ δe κe a k δ κ)
    (hG : ∀ E e, evalWithPowers I P E (.app1 o₂ e) = G (evalWithPowers I P E e)) {v : 𝕜}
    (hF : DefinedWithPowers I P (Function.update env x v) (undefinedAtZerosOf F [.app1 o₂ φ])) : G (a + k * v) ≠ 0 := by
  have := (((definedWithPowers_excludedExpressionsNonzero I P _ _ _).1 hF).2 _ (List.mem_singleton_self _)).2
  rwa [hG, (fr.arg _ (.update v)).2, Function.update_self] at this

section Functions

variable (F₀ : TrigAndExpLaws I) (u : 𝕜)
include F₀

theorem TrigAndExpLaws.cos_sq_eq_inv_one_add_tan_sq (h : I.cos u ≠ 0) : I.cos u ^ 2 = (1 + I.tan u ^ 2)⁻¹ := by
  rw [F₀.tan_eq]
  field_simp
  rw [eq_div_iff (by rw [add_comm, F₀.sq]; exact one_ne_zero), add_comm (I.cos u ^ 2), F₀.sq, mul_one]

theorem TrigAndExpLaws.sin_sq_eq_inv_one_add_cot_sq (h : I.sin u ≠ 0) : I.sin u ^ 2 = (1 + I.fn .cot u ^ 2)⁻¹ := by
  rw [F₀.cot_eq]
  field_simp
  rw [eq_div_iff (by rw [F₀.sq]; exact one_ne_zero), F₀.sq, mul_one]

theorem TrigAndExpLaws.sin_eq_tan_mul_cos (h : I.cos u ≠ 0) : I.sin u = I.tan u * I.cos u := by
  rw [F₀.tan_eq, inv_mul_cancel_right₀ h]

theorem TrigAndExpLaws.cos_eq_cot_mul_sin (h : I.sin u ≠ 0) : I.cos u = I.fn .cot u * I.sin u := by
  rw [F₀.cot_eq, inv_mul_cancel_right₀ h]

end Functions

end OSR.FractionalPower
