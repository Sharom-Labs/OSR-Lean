module

public import OSR.Toolkit.RootSubstitution

@[expose] public section

/-!
# More subexpressions for the substitution `y = u ^ (1/k)`

`Agree` for `x`, linear terms and quadratics in terms of `y ^ k = a + b x`, for powers of `a + b x`,
and for `x ^ j` with `j = 2 n`.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus

section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {A B env : String → 𝕜} {v w y : 𝕜} {x n m : String} {a b c d j : String} {F G H g h : Expr} {q : ℚ}

/-- `y ^ k = u`. -/
theorem IsRootSubstitutionAt.evalWithPowers_variable_pow_denominator (K : PowerDerivativeLaws I P) (r : IsRootSubstitutionAt I P env x g m q v y w) :
    DefinedWithPowers I P (Function.update env x y) (.pow (.var x) (.head ⟨"rubi1", "Denominator"⟩
      (.args [.var m]))) ∧
      evalWithPowers I P (Function.update env x y) (.pow (.var x) (.head ⟨"rubi1", "Denominator"⟩
        (.args [.var m]))) = evalWithPowers I P (Function.update env x v) g := by
  obtain ⟨hd, he⟩ := r.den y
  obtain ⟨d', e'⟩ := r.pow_of_integer_exponent K q.den hd (by simpa using he)
  exact ⟨d', by rw [e', r.base, zpow_natCast]⟩

/-- `y ^ (2 k) = u ^ 2`. -/
theorem IsRootSubstitutionAt.evalWithPowers_variable_pow_two_mul_denominator (K : PowerDerivativeLaws I P) (r : IsRootSubstitutionAt I P env x g m q v y w) :
    DefinedWithPowers I P (Function.update env x y) (.pow (.var x) (.app2 .mul (.int 2)
      (.head ⟨"rubi1", "Denominator"⟩ (.args [.var m])))) ∧
      evalWithPowers I P (Function.update env x y) (.pow (.var x) (.app2 .mul (.int 2)
        (.head ⟨"rubi1", "Denominator"⟩ (.args [.var m])))) =
        evalWithPowers I P (Function.update env x v) g ^ 2 := by
  obtain ⟨hd, he⟩ := r.den y
  obtain ⟨d', e'⟩ := r.pow_of_integer_exponent K (q.den * 2) (e := .app2 .mul (.int 2)
    (.head ⟨"rubi1", "Denominator"⟩ (.args [.var m]))) ⟨trivial, hd⟩ (by
      simp only [evalWithPowers] at he ⊢
      rw [he]
      push_cast
      ring)
  exact ⟨d', by rw [e', r.base, zpow_mul, zpow_natCast, zpow_ofNat]⟩

theorem definedWithPowers_sq (e : Expr) (he : DefinedWithPowers I P A e) : DefinedWithPowers I P A (.pow e (.int 2)) :=
  ⟨he, trivial, .inl ⟨rfl, 2, by simp [evalWithPowers], fun h => absurd h (by decide)⟩⟩

theorem evalWithPowers_sq (K : PowerDerivativeLaws I P) (e : Expr) :
    evalWithPowers I P A (.pow e (.int 2)) = evalWithPowers I P A e ^ 2 := by
  have := K.pow_int (evalWithPowers I P A e) 2
  rwa [zpow_ofNat] at this

theorem definedWithPowers_inv (e : Expr) (he : DefinedWithPowers I P A e) (h : evalWithPowers I P A e ≠ 0) :
    DefinedWithPowers I P A (.pow e (.int (-1))) :=
  ⟨he, trivial, .inl ⟨rfl, -1, by simp [evalWithPowers], fun _ => h⟩⟩

theorem evalWithPowers_inv (K : PowerDerivativeLaws I P) (e : Expr) :
    evalWithPowers I P A (.pow e (.int (-1))) = (evalWithPowers I P A e)⁻¹ := by
  simp only [evalWithPowers, Int.cast_neg, Int.cast_one, K.pow_neg_one]

theorem evalWithPowers_add (e h : Expr) :
    evalWithPowers I P A (.app2 .add e h) = evalWithPowers I P A e + evalWithPowers I P A h := rfl

theorem evalWithPowers_mul (e h : Expr) :
    evalWithPowers I P A (.app2 .mul e h) = evalWithPowers I P A e * evalWithPowers I P A h := rfl

theorem evalWithPowers_int (z : ℤ) : evalWithPowers I P A (.int z) = z := rfl

theorem evalWithPowers_var (n : String) : evalWithPowers I P A (.var n) = A n := rfl

theorem definedWithPowers_add_iff_and_mul_iff (e h : Expr) : (DefinedWithPowers I P A (.app2 .add e h) ↔
      DefinedWithPowers I P A e ∧ DefinedWithPowers I P A h) ∧
    (DefinedWithPowers I P A (.app2 .mul e h) ↔ DefinedWithPowers I P A e ∧ DefinedWithPowers I P A h) :=
  ⟨Iff.rfl, Iff.rfl⟩

theorem definedWithPowers_variable_and_integer_literal (n : String) (z : ℤ) :
    DefinedWithPowers I P A (.var n) ∧ DefinedWithPowers I P A (.int z) := ⟨trivial, trivial⟩

/-- `x = -a / b + y ^ k / b`, where `y ^ k = a + b x`. -/
theorem EqualValues.variable_of_linear_root_substitution (K : PowerDerivativeLaws I P)
    (r : IsRootSubstitutionAt I P env x (.app2 .add (.var a) (.app2 .mul (.var b) (.var x))) m q v y w)
    (hb : env b ≠ 0) (hax : a ≠ x := by decide) (hbx : b ≠ x := by decide) :
    EqualValues I P (Function.update env x v) (Function.update env x y)
      (.var x)
      (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var a)) (.pow (.var b) (.int (-1))))
        (.app2 .mul (.pow (.var x) (.head ⟨"rubi1", "Denominator"⟩ (.args [.var m]))) (.pow (.var
        b) (.int (-1))))) := fun _ => by
  obtain ⟨d₁, e₁⟩ := r.evalWithPowers_variable_pow_denominator K
  have hb' : evalWithPowers I P (Function.update env x y) (.var b) ≠ 0 := by
    rwa [evalWithPowers_var, Function.update_of_ne hbx]
  have hi := definedWithPowers_inv (I := I) (P := P) (A := Function.update env x y) (.var b) trivial hb'
  constructor
  · simp only [(definedWithPowers_add_iff_and_mul_iff _ _).1, (definedWithPowers_add_iff_and_mul_iff _ _).2, (definedWithPowers_variable_and_integer_literal _ 0).1, (definedWithPowers_variable_and_integer_literal ""
      _).2, d₁, hi, and_self]
  · simp only [evalWithPowers_add, evalWithPowers_mul, evalWithPowers_inv K, evalWithPowers_int, evalWithPowers_var, e₁, Function.update_of_ne hax,
      Function.update_of_ne hbx,
      Function.update_self]
    push_cast
    field_simp
    ring

/-- `x = y ^ k / b - a / b`, where `y ^ k = a + b x`. -/
theorem EqualValues.variable_of_linear_root_substitution_root_first (K : PowerDerivativeLaws I P)
    (r : IsRootSubstitutionAt I P env x (.app2 .add (.var a) (.app2 .mul (.var b) (.var x))) m q v y w)
    (hb : env b ≠ 0) (hax : a ≠ x := by decide) (hbx : b ≠ x := by decide) :
    EqualValues I P (Function.update env x v) (Function.update env x y)
      (.var x)
      (.app2 .add (.app2 .mul (.pow (.var x) (.head ⟨"rubi1", "Denominator"⟩ (.args [.var m])))
        (.pow (.var b) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var a)) (.pow (.var b)
        (.int (-1))))) := fun _ => by
  obtain ⟨d₁, e₁⟩ := r.evalWithPowers_variable_pow_denominator K
  have hb' : evalWithPowers I P (Function.update env x y) (.var b) ≠ 0 := by
    rwa [evalWithPowers_var, Function.update_of_ne hbx]
  have hi := definedWithPowers_inv (I := I) (P := P) (A := Function.update env x y) (.var b) trivial hb'
  constructor
  · simp only [(definedWithPowers_add_iff_and_mul_iff _ _).1, (definedWithPowers_add_iff_and_mul_iff _ _).2, (definedWithPowers_variable_and_integer_literal _ 0).1, (definedWithPowers_variable_and_integer_literal ""
      _).2, d₁, hi, and_self]
  · simp only [evalWithPowers_add, evalWithPowers_mul, evalWithPowers_inv K, evalWithPowers_int, evalWithPowers_var, e₁, Function.update_of_ne hax,
      Function.update_of_ne hbx,
      Function.update_self]
    push_cast
    field_simp
    ring

/-- `x = y ^ k / b`, where `y ^ k = b x`. -/
theorem EqualValues.variable_of_scaled_root_substitution (K : PowerDerivativeLaws I P)
    (r : IsRootSubstitutionAt I P env x (.app2 .mul (.var b) (.var x)) m q v y w)
    (hb : env b ≠ 0) (hbx : b ≠ x := by decide) :
    EqualValues I P (Function.update env x v) (Function.update env x y)
      (.var x)
      (.app2 .mul (.pow (.var x) (.head ⟨"rubi1", "Denominator"⟩ (.args [.var m]))) (.pow (.var b)
        (.int (-1)))) := fun _ => by
  obtain ⟨d₁, e₁⟩ := r.evalWithPowers_variable_pow_denominator K
  have hb' : evalWithPowers I P (Function.update env x y) (.var b) ≠ 0 := by
    rwa [evalWithPowers_var, Function.update_of_ne hbx]
  have hi := definedWithPowers_inv (I := I) (P := P) (A := Function.update env x y) (.var b) trivial hb'
  constructor
  · simp only [(definedWithPowers_add_iff_and_mul_iff _ _).1, (definedWithPowers_add_iff_and_mul_iff _ _).2, (definedWithPowers_variable_and_integer_literal _ 0).1, (definedWithPowers_variable_and_integer_literal ""
      _).2, d₁, hi, and_self]
  · simp only [evalWithPowers_add, evalWithPowers_mul, evalWithPowers_inv K, evalWithPowers_int, evalWithPowers_var, e₁, Function.update_of_ne hbx,
      Function.update_self]
    push_cast
    field_simp

/-- `c x = -a c / b + c y ^ k / b`, where `y ^ k = a + b x`. -/
theorem EqualValues.mul_variable_of_linear_root_substitution (K : PowerDerivativeLaws I P)
    (r : IsRootSubstitutionAt I P env x (.app2 .add (.var a) (.app2 .mul (.var b) (.var x))) m q v y w)
    (hb : env b ≠ 0) (hax : a ≠ x := by decide) (hbx : b ≠ x := by decide) (hcx : c ≠ x := by
      decide) :
    EqualValues I P (Function.update env x v) (Function.update env x y)
      (.app2 .mul (.var c) (.var x))
      (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var a)) (.var c)) (.pow (.var
        b) (.int (-1)))) (.app2 .mul (.app2 .mul (.var c) (.pow (.var x) (.head ⟨"rubi1",
        "Denominator"⟩ (.args [.var m])))) (.pow (.var b) (.int (-1))))) := fun _ => by
  obtain ⟨d₁, e₁⟩ := r.evalWithPowers_variable_pow_denominator K
  have hb' : evalWithPowers I P (Function.update env x y) (.var b) ≠ 0 := by
    rwa [evalWithPowers_var, Function.update_of_ne hbx]
  have hi := definedWithPowers_inv (I := I) (P := P) (A := Function.update env x y) (.var b) trivial hb'
  constructor
  · simp only [(definedWithPowers_add_iff_and_mul_iff _ _).1, (definedWithPowers_add_iff_and_mul_iff _ _).2, (definedWithPowers_variable_and_integer_literal _ 0).1, (definedWithPowers_variable_and_integer_literal ""
      _).2, d₁, hi, and_self]
  · simp only [evalWithPowers_add, evalWithPowers_mul, evalWithPowers_inv K, evalWithPowers_int, evalWithPowers_var, e₁, Function.update_of_ne hax,
      Function.update_of_ne hbx, Function.update_of_ne hcx,
      Function.update_self]
    push_cast
    field_simp
    ring

/-- `c + d x = (b c - a d) / b + d y ^ k / b`, where `y ^ k = a + b x`. -/
theorem EqualValues.linear_of_linear_root_substitution_common_denominator (K : PowerDerivativeLaws I P)
    (r : IsRootSubstitutionAt I P env x (.app2 .add (.var a) (.app2 .mul (.var b) (.var x))) m q v y w)
    (hb : env b ≠ 0) (hax : a ≠ x := by decide) (hbx : b ≠ x := by decide) (hcx : c ≠ x := by
      decide) (hdx : d ≠ x := by decide) :
    EqualValues I P (Function.update env x v) (Function.update env x y)
      (.app2 .add (.var c) (.app2 .mul (.var d) (.var x)))
      (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var b) (.var c)) (.app2 .mul (.app2 .mul
        (.int (-1)) (.var a)) (.var d))) (.pow (.var b) (.int (-1)))) (.app2 .mul (.app2 .mul
        (.var d) (.pow (.var x) (.head ⟨"rubi1", "Denominator"⟩ (.args [.var m])))) (.pow (.var b)
        (.int (-1))))) := fun _ => by
  obtain ⟨d₁, e₁⟩ := r.evalWithPowers_variable_pow_denominator K
  have hb' : evalWithPowers I P (Function.update env x y) (.var b) ≠ 0 := by
    rwa [evalWithPowers_var, Function.update_of_ne hbx]
  have hi := definedWithPowers_inv (I := I) (P := P) (A := Function.update env x y) (.var b) trivial hb'
  constructor
  · simp only [(definedWithPowers_add_iff_and_mul_iff _ _).1, (definedWithPowers_add_iff_and_mul_iff _ _).2, (definedWithPowers_variable_and_integer_literal _ 0).1, (definedWithPowers_variable_and_integer_literal ""
      _).2, d₁, hi, and_self]
  · simp only [evalWithPowers_add, evalWithPowers_mul, evalWithPowers_inv K, evalWithPowers_int, evalWithPowers_var, e₁, Function.update_of_ne hax,
      Function.update_of_ne hbx, Function.update_of_ne hcx, Function.update_of_ne hdx,
      Function.update_self]
    push_cast
    field_simp
    ring

/-- `c + d x ^ 2` as a polynomial in `y ^ k = a + b x`. -/
theorem EqualValues.quadratic_binomial_of_linear_root_substitution (K : PowerDerivativeLaws I P)
    (r : IsRootSubstitutionAt I P env x (.app2 .add (.var a) (.app2 .mul (.var b) (.var x))) m q v y w)
    (hb : env b ≠ 0) (hax : a ≠ x := by decide) (hbx : b ≠ x := by decide) (hcx : c ≠ x := by
      decide) (hdx : d ≠ x := by decide) :
    EqualValues I P (Function.update env x v) (Function.update env x y)
      (.app2 .add (.var c) (.app2 .mul (.var d) (.pow (.var x) (.int 2))))
      (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var d) (.pow (.var a) (.int
        2))) (.app2 .mul (.var c) (.pow (.var b) (.int 2)))) (.pow (.pow (.var b) (.int 2)) (.int
        (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2))
        (.var d)) (.var a)) (.pow (.var x) (.head ⟨"rubi1", "Denominator"⟩ (.args [.var m]))))
        (.pow (.pow (.var b) (.int 2)) (.int (-1))))) (.app2 .mul (.app2 .mul (.var d) (.pow (.var
        x) (.app2 .mul (.int 2) (.head ⟨"rubi1", "Denominator"⟩ (.args [.var m]))))) (.pow (.pow
        (.var b) (.int 2)) (.int (-1))))) := fun _ => by
  obtain ⟨d₁, e₁⟩ := r.evalWithPowers_variable_pow_denominator K
  obtain ⟨d₂, e₂⟩ := r.evalWithPowers_variable_pow_two_mul_denominator K
  have hb' : evalWithPowers I P (Function.update env x y) (.var b) ≠ 0 := by
    rwa [evalWithPowers_var, Function.update_of_ne hbx]
  have hs := definedWithPowers_inv (I := I) (P := P) (A := Function.update env x y) _ (definedWithPowers_sq (.var b)
    trivial)
    (by rw [evalWithPowers_sq K]; exact pow_ne_zero 2 hb')
  constructor
  · simp only [(definedWithPowers_add_iff_and_mul_iff _ _).1, (definedWithPowers_add_iff_and_mul_iff _ _).2, (definedWithPowers_variable_and_integer_literal _ 0).1, (definedWithPowers_variable_and_integer_literal ""
      _).2, d₁, d₂, hs, definedWithPowers_sq (.var _) trivial, and_self]
  · simp only [evalWithPowers_add, evalWithPowers_mul, evalWithPowers_inv K, evalWithPowers_int, evalWithPowers_var, e₁, e₂, evalWithPowers_sq K,
      Function.update_of_ne hax, Function.update_of_ne hbx, Function.update_of_ne hcx,
      Function.update_of_ne hdx,
      Function.update_self]
    push_cast
    field_simp
    ring

/-- `c + d x + n x ^ 2` as a polynomial in `y ^ k = a + b x`. -/
theorem EqualValues.quadratic_trinomial_of_linear_root_substitution (K : PowerDerivativeLaws I P)
    (r : IsRootSubstitutionAt I P env x (.app2 .add (.var a) (.app2 .mul (.var b) (.var x))) m q v y w)
    (hb : env b ≠ 0) (hax : a ≠ x := by decide) (hbx : b ≠ x := by decide) (hcx : c ≠ x := by
      decide) (hdx : d ≠ x := by decide) (hnx : n ≠ x := by decide) :
    EqualValues I P (Function.update env x v) (Function.update env x y)
      (.app2 .add (.app2 .add (.var c) (.app2 .mul (.var d) (.var x))) (.app2 .mul (.var n) (.pow
        (.var x) (.int 2))))
      (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var n) (.pow (.var
        a) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var d)) (.var a)) (.var
        b))) (.app2 .mul (.var c) (.pow (.var b) (.int 2)))) (.pow (.pow (.var b) (.int 2)) (.int
        (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2
        .mul (.int 2) (.var n)) (.var a)) (.app2 .mul (.app2 .mul (.int (-1)) (.var d)) (.var
        b)))) (.pow (.var x) (.head ⟨"rubi1", "Denominator"⟩ (.args [.var m])))) (.pow (.pow (.var
        b) (.int 2)) (.int (-1))))) (.app2 .mul (.app2 .mul (.var n) (.pow (.var x) (.app2 .mul
        (.int 2) (.head ⟨"rubi1", "Denominator"⟩ (.args [.var m]))))) (.pow (.pow (.var b) (.int
        2)) (.int (-1))))) := fun _ => by
  obtain ⟨d₁, e₁⟩ := r.evalWithPowers_variable_pow_denominator K
  obtain ⟨d₂, e₂⟩ := r.evalWithPowers_variable_pow_two_mul_denominator K
  have hb' : evalWithPowers I P (Function.update env x y) (.var b) ≠ 0 := by
    rwa [evalWithPowers_var, Function.update_of_ne hbx]
  have hs := definedWithPowers_inv (I := I) (P := P) (A := Function.update env x y) _ (definedWithPowers_sq (.var b)
    trivial)
    (by rw [evalWithPowers_sq K]; exact pow_ne_zero 2 hb')
  constructor
  · simp only [(definedWithPowers_add_iff_and_mul_iff _ _).1, (definedWithPowers_add_iff_and_mul_iff _ _).2, (definedWithPowers_variable_and_integer_literal _ 0).1, (definedWithPowers_variable_and_integer_literal ""
      _).2, d₁, d₂, hs, definedWithPowers_sq (.var _) trivial, and_self]
  · simp only [evalWithPowers_add, evalWithPowers_mul, evalWithPowers_inv K, evalWithPowers_int, evalWithPowers_var, e₁, e₂, evalWithPowers_sq K,
      Function.update_of_ne hax, Function.update_of_ne hbx, Function.update_of_ne hcx,
      Function.update_of_ne hdx, Function.update_of_ne hnx,
      Function.update_self]
    push_cast
    field_simp
    ring

/-- `n` is rational where `2 / n` is an integer. -/
theorem exists_rat_eq_of_two_div_integer (K : PowerDerivativeLaws I P)
    (h : ConditionHoldsWithPowers I P env (.int (.app2 .mul (.int 2) (.pow (.var n) (.int (-1)))))) :
    ∃ q : ℚ, env n = q := by
  obtain ⟨z, hz⟩ := h.2
  have hz := (I.toInt?_eq _ _).1 hz
  rw [evalWithPowers_mul, evalWithPowers_int, evalWithPowers_inv K, evalWithPowers_var] at hz
  refine ⟨2 / z, ?_⟩
  push_cast
  rw [← hz]
  push_cast
  rw [← div_eq_mul_inv, div_div_cancel₀ two_ne_zero]

/-- `u ^ m = y ^ (k m)` for every base `u`. -/
theorem EqualValues.base_pow_of_root_substitution (K : PowerDerivativeLaws I P) (r : IsRootSubstitutionAt I P env x g m q v y w)
    (hmx : m ≠ x := by decide) :
    EqualValues I P (Function.update env x v) (Function.update env x y) (.pow g (.var m))
      (.pow (.var x) (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [.var m])) (.var m))) := by
  intro _
  obtain ⟨hd, he⟩ := r.den y
  have hk : (q.den : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
  obtain ⟨d', e'⟩ := r.pow_of_integer_exponent K q.num (e := .app2 .mul (.head ⟨"rubi1", "Denominator"⟩
    (.args [.var m])) (.var m)) ⟨hd, trivial⟩ (by
    simp only [evalWithPowers] at he ⊢
    rw [he, Function.update_of_ne hmx, r.exp, Rat.cast_def]
    field_simp)
  refine ⟨d', e'.trans ?_⟩
  have := r.pow
  simp only [evalWithPowers, Function.update_of_ne hmx] at this ⊢
  exact this.symm

/-- `F G u ^ m = y ^ (k m + k - 1) F' G' · u ^ (1/k - 1)`. -/
theorem EqualValuesUpToFactor.mul_mul_base_pow_of_root_substitution {F' : Expr} (K : PowerDerivativeLaws I P) (r : IsRootSubstitutionAt I P env x g m q v y w)
    (hF : EqualValues I P (Function.update env x v) (Function.update env x y) F F')
    (hG : EqualValues I P (Function.update env x v) (Function.update env x y) G H)
    (hmx : m ≠ x := by decide) :
    EqualValuesUpToFactor I P w (Function.update env x v) (Function.update env x y)
      (.app2 .mul (.app2 .mul F G) (.pow g (.var m)))
      (.app2 .mul (.app2 .mul (.pow (.var x) (.app2 .add (.app2 .add (.app2 .mul
        (.head ⟨"rubi1", "Denominator"⟩ (.args [.var m])) (.var m))
        (.head ⟨"rubi1", "Denominator"⟩ (.args [.var m]))) (.app2 .mul (.int (-1)) (.int 1)))) F')
        H) := by
  intro h
  obtain ⟨d₁, e₁⟩ := hF h.1.1
  obtain ⟨d₂, e₂⟩ := hG h.1.2
  obtain ⟨hd, he⟩ := r.den y
  have hk : (q.den : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
  obtain ⟨d', e'⟩ := r.pow_of_integer_exponent K (q.num + q.den - 1)
    (e := .app2 .add (.app2 .add (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [.var m]))
      (.var m)) (.head ⟨"rubi1", "Denominator"⟩ (.args [.var m]))) (.app2 .mul (.int (-1)) (.int 1)))
    ⟨⟨⟨hd, trivial⟩, hd⟩, trivial, trivial⟩ (by
      simp only [evalWithPowers] at he ⊢
      rw [he, Function.update_of_ne hmx, r.exp, Rat.cast_def]
      push_cast
      field_simp
      ring)
  refine ⟨⟨⟨d', d₁⟩, d₂⟩, ?_⟩
  have hp : evalWithPowers I P (Function.update env x v) (.pow g (.var m)) = y ^ q.num := by
    rw [show evalWithPowers I P _ (.pow _ _) = P.pow _ _ from rfl, evalWithPowers_var, Function.update_of_ne hmx, r.pow]
  simp only [evalWithPowers_mul, e', e₁, e₂, hp, r.weight]
  rw [zpow_sub₀ r.ne, zpow_add₀ r.ne, zpow_natCast, zpow_one]
  have := r.ne
  field_simp

/-- `d x ^ j = d y ^ (2 k n) / b ^ (2 n)`, where `j = 2 n` for an integer parameter `n`. -/
theorem EqualValues.mul_pow_two_mul_of_scaled_root_substitution (K : PowerDerivativeLaws I P)
    (r : IsRootSubstitutionAt I P env x (.app2 .mul (.var b) (.var x)) m q v y w) (hb : env b ≠ 0)
    (hn : ConditionHoldsWithPowers I P env (.int (.var n)))
    (hj : ConditionHoldsWithPowers I P env (.eq (.var j) (.app2 .mul (.int 2) (.var n))))
    (hnx : n ≠ x := by decide) (hjx : j ≠ x := by decide) (hbx : b ≠ x := by decide)
    (hdx : d ≠ x := by decide) :
    EqualValues I P (Function.update env x v) (Function.update env x y)
      (.app2 .mul (.var d) (.pow (.var x) (.var j)))
      (.app2 .mul (.app2 .mul (.var d) (.pow (.var x) (.app2 .mul (.app2 .mul (.int 2)
        (.head ⟨"rubi1", "Denominator"⟩ (.args [.var m]))) (.var n))))
        (.pow (.pow (.var b) (.app2 .mul (.int 2) (.var n))) (.int (-1)))) := fun _ => by
  obtain ⟨z, hz⟩ := exists_int_eq_of_condition hn
  have hj' : env j = ((2 * z : ℤ) : 𝕜) := by
    have := hj.2.2
    simp only [evalWithPowers, hz] at this
    rw [this]
    push_cast
    ring
  have hbz : env b ^ (2 * z) ≠ 0 := zpow_ne_zero _ hb
  have hp : evalWithPowers I P (Function.update env x y) (.app2 .mul (.int 2) (.var n)) =
      ((2 * z : ℤ) : 𝕜) := by
    rw [evalWithPowers_mul, evalWithPowers_int, evalWithPowers_var, Function.update_of_ne hnx, hz]
    push_cast
    ring
  have hpb : evalWithPowers I P (Function.update env x y) (.pow (.var b) (.app2 .mul (.int 2) (.var n))) =
      env b ^ (2 * z) := by
    rw [show evalWithPowers I P _ (.pow _ _) = P.pow _ _ from rfl, hp, evalWithPowers_var, Function.update_of_ne hbx,
      K.pow_int]
  obtain ⟨d₁, e₁⟩ := r.evalWithPowers_two_mul_denominator_mul_variable hj hnx
  obtain ⟨d', e'⟩ := r.pow_of_integer_exponent K (q.den * (2 * z)) d₁ (by
    rw [e₁, hj']
    push_cast
    ring)
  refine ⟨⟨⟨trivial, d'⟩, definedWithPowers_inv _ ⟨trivial, ⟨trivial, trivial⟩, .inr ?_⟩ (hpb ▸ hbz)⟩, ?_⟩
  · rw [hp, evalWithPowers_var, Function.update_of_ne hbx]
    exact K.int_defined _ _ hb
  · have hx : evalWithPowers I P (Function.update env x v) (.pow (.var x) (.var j)) = v ^ (2 * z) := by
      rw [show evalWithPowers I P _ (.pow _ _) = P.pow _ _ from rfl, evalWithPowers_var, evalWithPowers_var,
        Function.update_self, Function.update_of_ne hjx, hj', K.pow_int]
    have h := r.base
    rw [evalWithPowers_mul, evalWithPowers_var, evalWithPowers_var, Function.update_self, Function.update_of_ne hbx] at h
    simp only [evalWithPowers_mul, evalWithPowers_inv K, hpb, e', hx, evalWithPowers_var, Function.update_of_ne hdx]
    rw [zpow_mul, zpow_natCast, ← h, mul_zpow]
    field_simp

end

end OSR.FractionalPower
