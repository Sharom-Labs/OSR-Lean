module

public import OSR.FractionalPower.Functions
import Mathlib.Data.String.Basic
import OSR.Toolkit.LiteralSubstitution
import OSR.Toolkit.SubstitutionRule

@[expose] public section

/-!
# Integrands carried through a substitution

Under `y = g(x)` most integrands `F` differ from the residual integrand `H` only at a few powers of
`x`.  Two relations, built up along the two expressions, compare them:

* `Agree I P A B e h`: where `e` is defined at `A`, `h` is defined at `B` and has the same value;
* `Carry I P w A B e h`: the same with `e = h · w`, where `w` is a factor of `g'`.

`A` and `B` are assignments that give `x` the values `v` and `g(v)`.  There is one lemma for each
way to build an expression, so a proof is a term with the shape of the integrand, and only the
powers of `x` need an argument.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

section

variable {α : Type} [Field α] {I : FieldInterpretation α} {P : PowerExtension I} {A B : String → α} {w : α}
  {a b c a' b' c' e h : Expr}

variable (I P) in
/-- Where `e` is defined at `A`, `h` is defined at `B` and has the same value. -/
def EqualValues (A B : String → α) (e h : Expr) : Prop :=
  DefinedWithPowers I P A e → DefinedWithPowers I P B h ∧ evalWithPowers I P B h = evalWithPowers I P A e

variable (I P) in
/-- `EqualValues` for argument lists. -/
def EqualArgumentValues (A B : String → α) (e h : Expr) : Prop :=
  DefinedArgumentsWithPowers I P A e → DefinedArgumentsWithPowers I P B h ∧ evalArgumentsWithPowers I P B h = evalArgumentsWithPowers I P A e

variable (I P) in
/-- Where `e` is defined at `A`, `h` is defined at `B`, and `e = h · w`. -/
def EqualValuesUpToFactor (w : α) (A B : String → α) (e h : Expr) : Prop :=
  DefinedWithPowers I P A e → DefinedWithPowers I P B h ∧ evalWithPowers I P A e = evalWithPowers I P B h * w

theorem EqualValues.var {n : String} (h : B n = A n) : EqualValues I P A B (.var n) (.var n) :=
  fun _ => ⟨trivial, h⟩

theorem EqualValues.int (z : ℤ) : EqualValues I P A B (.int z) (.int z) := fun _ => ⟨trivial, rfl⟩

theorem EqualValues.const (z : Const) : EqualValues I P A B (.const z) (.const z) :=
  fun _ => ⟨trivial, by cases z; rfl⟩

theorem EqualValues.app1 (o : UnaryOperation) (ha : EqualValues I P A B a a') : EqualValues I P A B (.app1 o a) (.app1 o a') := by
  intro h
  cases o <;> simp only [DefinedWithPowers] at h <;>
    first
    | (obtain ⟨d, e⟩ := ha h.1; exact ⟨⟨d, e ▸ h.2⟩, by simp only [evalWithPowers, e]⟩)
    | (obtain ⟨d, e⟩ := ha h; exact ⟨d, by simp only [evalWithPowers, e]⟩)

theorem EqualValues.app2 (o : BinaryOperation) (ha : EqualValues I P A B a a') (hb : EqualValues I P A B b b') :
    EqualValues I P A B (.app2 o a b) (.app2 o a' b') := by
  intro h
  cases o <;> simp only [DefinedWithPowers] at h <;>
    first
    | (obtain ⟨d, e⟩ := ha h.1; obtain ⟨d', e'⟩ := hb h.2.1
       exact ⟨⟨d, d', by first | (rw [e']; exact h.2.2) | (rw [e, e']; exact h.2.2)⟩,
         by simp only [evalWithPowers, e, e']⟩)
    | (obtain ⟨d, e⟩ := ha h.1; obtain ⟨d', e'⟩ := hb h.2
       exact ⟨⟨d, d'⟩, by simp only [evalWithPowers, e, e']⟩)

theorem EqualValues.pow (ha : EqualValues I P A B a a') (hb : EqualValues I P A B b b')
    (hc : b.closed = true → b'.closed = true) : EqualValues I P A B (.pow a b) (.pow a' b') := by
  intro h
  obtain ⟨d, e⟩ := ha h.1
  obtain ⟨d', e'⟩ := hb h.2.1
  refine ⟨⟨d, d', ?_⟩, by simp only [evalWithPowers, e, e']⟩
  rw [e, e']
  exact h.2.2.imp_left (And.imp_left hc)

theorem EqualValues.head (s : OpenMathSymbol) (ha : EqualArgumentValues I P A B a a') :
    EqualValues I P A B (.head s a) (.head s a') := by
  intro h
  obtain ⟨d, e⟩ := ha h.1
  exact ⟨⟨d, e ▸ h.2⟩, by simp only [evalWithPowers, e]⟩

theorem EqualValues.fn (s : String) (ha : EqualArgumentValues I P A B a a') :
    EqualValues I P A B (.fn s a) (.fn s a') := by
  intro h
  obtain ⟨d, e⟩ := ha h.1
  exact ⟨⟨d, e ▸ h.2⟩, by simp only [evalWithPowers, e]⟩

/-- A binder over `x` reads the same bodies whatever the value of `x` is. -/
theorem EqualValues.bind (s : OpenMathSymbol) (b : Expr) {env : String → α} {x : String} {v y : α}
    (ha : EqualArgumentValues I P (Function.update env x v) (Function.update env x y) a a') :
    EqualValues I P (Function.update env x v) (Function.update env x y) (.bind s x b a)
      (.bind s x b a') := by
  intro h
  simp only [DefinedWithPowers, evalBodiesAsFunctions_update, definedSomewhere_update] at h
  obtain ⟨d, e⟩ := ha h.1
  refine ⟨?_, by simp only [evalWithPowers, e, evalBodies_update]⟩
  simp only [DefinedWithPowers, evalBodiesAsFunctions_update, definedSomewhere_update, e]
  exact ⟨d, h.2⟩

theorem EqualArgumentValues.nil : EqualArgumentValues I P A B .nil .nil := fun _ => ⟨trivial, rfl⟩

theorem EqualArgumentValues.cons (ha : EqualValues I P A B a a') (hb : EqualArgumentValues I P A B b b') :
    EqualArgumentValues I P A B (.cons a b) (.cons a' b') := by
  intro h
  obtain ⟨d, e⟩ := ha h.1
  obtain ⟨d', e'⟩ := hb h.2
  exact ⟨⟨d, d'⟩, by simp only [evalArgumentsWithPowers, e, e']⟩

theorem EqualValues.trans {C : String → α} (h₁ : EqualValues I P A B a b) (h₂ : EqualValues I P B C b c) :
    EqualValues I P A C a c := fun h => by
  obtain ⟨d, e⟩ := h₁ h
  obtain ⟨d', e'⟩ := h₂ d
  exact ⟨d', e'.trans e⟩

theorem EqualValuesUpToFactor.mul_right (ha : EqualValuesUpToFactor I P w A B a a') (hb : EqualValues I P A B b b') :
    EqualValuesUpToFactor I P w A B (.app2 .mul a b) (.app2 .mul a' b') := by
  intro h
  obtain ⟨d, e⟩ := ha h.1
  obtain ⟨d', e'⟩ := hb h.2
  exact ⟨⟨d, d'⟩, by simp only [evalWithPowers, e, e']; ring⟩

theorem EqualValuesUpToFactor.mul_left (ha : EqualValues I P A B a a') (hb : EqualValuesUpToFactor I P w A B b b') :
    EqualValuesUpToFactor I P w A B (.app2 .mul a b) (.app2 .mul a' b') := by
  intro h
  obtain ⟨d, e⟩ := ha h.1
  obtain ⟨d', e'⟩ := hb h.2
  exact ⟨⟨d, d'⟩, by simp only [evalWithPowers, e, e']; ring⟩

/-- The factors may change places. -/
theorem EqualValuesUpToFactor.mul_left_swapped (ha : EqualValues I P A B a a') (hb : EqualValuesUpToFactor I P w A B b b') :
    EqualValuesUpToFactor I P w A B (.app2 .mul a b) (.app2 .mul b' a') := by
  intro h
  obtain ⟨d, e⟩ := ha h.1
  obtain ⟨d', e'⟩ := hb h.2
  exact ⟨⟨d', d⟩, by simp only [evalWithPowers, e, e']; ring⟩

/-- The factors may change places. -/
theorem EqualValuesUpToFactor.mul_right_swapped (ha : EqualValuesUpToFactor I P w A B a a') (hb : EqualValues I P A B b b') :
    EqualValuesUpToFactor I P w A B (.app2 .mul a b) (.app2 .mul b' a') := by
  intro h
  obtain ⟨d, e⟩ := ha h.1
  obtain ⟨d', e'⟩ := hb h.2
  exact ⟨⟨d', d⟩, by simp only [evalWithPowers, e, e']; ring⟩

/-- The factor `w` itself, times what the residual integrand keeps. -/
theorem EqualValuesUpToFactor.mul_of_left_is_factor (ha : DefinedWithPowers I P A a → evalWithPowers I P A a = w) (hb : EqualValues I P A B b b') :
    EqualValuesUpToFactor I P w A B (.app2 .mul a b) b' := by
  intro h
  obtain ⟨d, e⟩ := hb h.2
  exact ⟨d, by simp only [evalWithPowers, e, ha h.1]; ring⟩

/-- What the residual integrand keeps, times the factor `w` itself. -/
theorem EqualValuesUpToFactor.mul_factor (ha : EqualValues I P A B a a') (hb : DefinedWithPowers I P A b → evalWithPowers I P A b = w) :
    EqualValuesUpToFactor I P w A B (.app2 .mul a b) a' := by
  intro h
  obtain ⟨d, e⟩ := ha h.1
  exact ⟨d, by simp only [evalWithPowers, e, hb h.2]⟩

/-- `s` occurs in `e` outside a binder. -/
def _root_.OSR.Expr.occurs (s e : Expr) : Bool :=
  e = s || match e with
  | .app1 _ a | .head _ a | .fn _ a | .bind _ _ _ a => s.occurs a
  | .app2 _ a b | .pow a b | .cons a b => s.occurs a || s.occurs b
  | _ => false

/-- An expression that occurs in a defined expression is defined. -/
theorem definedWithPowers_of_occurs {s : Expr} (hs : s.isArgList = false) (e : Expr)
    (he : s.occurs e = true) :
    (DefinedWithPowers I P A e → DefinedWithPowers I P A s) ∧ (DefinedArgumentsWithPowers I P A e → DefinedWithPowers I P A s) := by
  induction e with
  | var n | int n | const n | nil =>
    have := hs
    simp only [Expr.occurs, Bool.or_false, decide_eq_true_eq] at he
    subst he
    simp_all [DefinedWithPowers, DefinedArgumentsWithPowers, Expr.isArgList]
  | cons a b iha ihb =>
    simp only [Expr.occurs, Bool.or_eq_true, decide_eq_true_eq] at he
    obtain rfl | he | he := he
    · simp [Expr.isArgList] at hs
    · exact ⟨fun h => h.elim, fun h => (iha he).1 h.1⟩
    · exact ⟨fun h => h.elim, fun h => (ihb he).2 h.2⟩
  | app1 o a ih =>
    refine ⟨fun h => ?_, fun h => h.elim⟩
    simp only [Expr.occurs, Bool.or_eq_true, decide_eq_true_eq] at he
    obtain rfl | he := he
    · exact h
    · cases o <;> simp only [DefinedWithPowers] at h <;> first | exact (ih he).1 h.1 | exact (ih he).1 h
  | app2 o a b iha ihb =>
    refine ⟨fun h => ?_, fun h => h.elim⟩
    simp only [Expr.occurs, Bool.or_eq_true, decide_eq_true_eq] at he
    obtain rfl | he | he := he
    · exact h
    · cases o <;> simp only [DefinedWithPowers] at h <;> exact (iha he).1 h.1
    · cases o <;> simp only [DefinedWithPowers] at h <;>
        first | exact (ihb he).1 h.2.1 | exact (ihb he).1 h.2
  | pow a b iha ihb =>
    refine ⟨fun h => ?_, fun h => h.elim⟩
    simp only [Expr.occurs, Bool.or_eq_true, decide_eq_true_eq] at he
    obtain rfl | he | he := he
    · exact h
    · exact (iha he).1 h.1
    · exact (ihb he).1 h.2.1
  | head s a ih | fn s a ih | bind s y b a _ ih =>
    refine ⟨fun h => ?_, fun h => h.elim⟩
    simp only [Expr.occurs, Bool.or_eq_true, decide_eq_true_eq] at he
    obtain rfl | he := he
    · exact h
    · exact (ih he).2 h.1

end

/-! ### The substitution `y = x ^ n` -/

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} {env : String → 𝕜} {v : 𝕜}
  {x n m j : String}

theorem PowerDerivativeLaws.hasStrictDerivAt (K : PowerDerivativeLaws I P) {u p : 𝕜} (h : P.powDefined u p) :
    HasStrictDerivAt (fun w => P.pow w p) (p * P.pow u (p - 1)) u := by
  have h1 : P.powDefined u (p - 1) := K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  exact hasStrictDerivAt_of_hasDerivAt_of_continuousAt (f' := fun w => p * P.pow w (p - 1))
    ((K.defined_nhds u p h).mono fun w hw => K.deriv w p hw)
    ((K.deriv u _ h1).continuousAt.const_mul p)

/-- `x ^ e` where `e = n k + (n - 1)`. -/
theorem PowerAlgebraLaws.pow_eq_pow_pow_mul_pow_sub_one (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) {q e e' : 𝕜} (k : ℤ)
    (hv : P.powDefined v q) (he' : e' = k) (he : e = q * k + (q - 1)) :
    P.powDefined (P.pow v q) e' ∧ P.pow v e = P.pow (P.pow v q) e' * P.pow v (q - 1) := by
  subst he' he
  obtain ⟨d, h⟩ := A.mul_int v q k hv
  refine ⟨K.int_defined _ _ (A.ne_zero _ _ hv), ?_⟩
  rw [(A.add v _ _ d (K.defined_of_eq_add_int (-1) hv (by push_cast; ring))).2, h, K.pow_int]

/-- `x ^ m = y ^ ((m + 1) / n - 1) · x ^ (n - 1)` for `y = x ^ n`. -/
theorem EqualValuesUpToFactor.pow_of_power_substitution (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (hv : P.powDefined v (env n))
    (hk : ConditionHoldsWithPowers I P env (.int (.app2 .mul (.app2 .add (.var m) (.int 1)) (.pow (.var n) (.int (-1))))))
    (hn : env n ≠ 0) (hmx : m ≠ x := by decide) (hnx : n ≠ x := by decide) :
    EqualValuesUpToFactor I P (P.pow v (env n - 1)) (Function.update env x v)
      (Function.update env x (P.pow v (env n))) (.pow (.var x) (.var m))
      (.pow (.var x) (.app2 .add
        (.app2 .mul (.app2 .add (.var m) (.int 1)) (.pow (.var n) (.int (-1))))
        (.app2 .mul (.int (-1)) (.int 1)))) := by
  intro _
  obtain ⟨-, k, hk⟩ := hk
  have hk := (I.toInt?_eq _ _).1 hk
  simp only [evalWithPowers, Int.cast_one, Int.cast_neg, K.pow_neg_one] at hk
  have := A.pow_eq_pow_pow_mul_pow_sub_one K (e := env m) (e' := (env m + 1) * (env n)⁻¹ + -1 * 1) (k - 1) hv
    (by rw [hk]; push_cast; ring) (by push_cast; rw [← hk]; field_simp; ring)
  simp [DefinedWithPowers, evalWithPowers, hmx, hnx, hn, K.pow_neg_one] at this ⊢
  exact this

/-- `x ^ n = y`. -/
theorem EqualValues.pow_eq_var_of_power_substitution (hnx : n ≠ x := by decide) :
    EqualValues I P (Function.update env x v) (Function.update env x (P.pow v (env n)))
      (.pow (.var x) (.var n)) (.var x) :=
  fun _ => ⟨trivial, by simp [evalWithPowers, hnx]⟩

/-- `x ^ j = y ^ (j / n)`. -/
theorem EqualValues.pow_eq_pow_div_of_power_substitution (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (hv : P.powDefined v (env n))
    (hk : ConditionHoldsWithPowers I P env (.int (.app2 .mul (.var j) (.pow (.var n) (.int (-1))))))
    (hn : env n ≠ 0) (hjx : j ≠ x := by decide) (hnx : n ≠ x := by decide) :
    EqualValues I P (Function.update env x v) (Function.update env x (P.pow v (env n)))
      (.pow (.var x) (.var j))
      (.pow (.var x) (.app2 .mul (.var j) (.pow (.var n) (.int (-1))))) := by
  intro _
  obtain ⟨-, k, hk⟩ := hk
  have hk := (I.toInt?_eq _ _).1 hk
  simp only [evalWithPowers, Int.cast_one, Int.cast_neg, K.pow_neg_one] at hk
  have hj : env j = env n * k := by rw [← hk]; field_simp
  have h := (A.mul_int v _ k hv).2
  have d := K.int_defined _ k (A.ne_zero _ _ hv)
  have e : env n * k * (env n)⁻¹ = k := by rw [← hj, hk]
  simp [DefinedWithPowers, evalWithPowers, hjx, hnx, hn, K.pow_neg_one, hj, e, h, d, K.pow_int]

/-- `x ^ n2 = y ^ 2` where `n2 = 2 n`. -/
theorem EqualValues.pow_eq_sq_of_power_substitution (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (hv : P.powDefined v (env n))
    (hk : ConditionHoldsWithPowers I P env (.eq (.var j) (.app2 .mul (.int 2) (.var n))))
    (hjx : j ≠ x := by decide) :
    EqualValues I P (Function.update env x v) (Function.update env x (P.pow v (env n)))
      (.pow (.var x) (.var j)) (.pow (.var x) (.int 2)) := by
  intro _
  have hj : env j = env n * (2 : ℤ) := by simpa [evalWithPowers, mul_comm] using hk.2.2
  have h := (A.mul_int v _ 2 hv).2
  simp [DefinedWithPowers, evalWithPowers, hjx, hj, K.pow_ofNat] at h ⊢
  exact h.symm

/-- `x ^ m` is the factor `x ^ (n - 1)` where `m = n - 1`. -/
theorem evalWithPowers_pow_eq_pow_sub_one
    (hk : ConditionHoldsWithPowers I P env (.eq (.app2 .add (.app2 .add (.var m) (.app2 .mul (.int (-1)) (.var n)))
      (.int 1)) (.int 0))) (hmx : m ≠ x := by decide) :
    evalWithPowers I P (Function.update env x v) (.pow (.var x) (.var m)) = P.pow v (env n - 1) := by
  have h := hk.2.2
  simp only [evalWithPowers, Int.cast_one, Int.cast_neg, Int.cast_zero] at h
  have : env m = env n - 1 := by linear_combination h
  simp [evalWithPowers, hmx, this]

theorem env_ne_zero_of_condition_ne_zero (h : ConditionHoldsWithPowers I P env (.ne (.var n) (.int 0))) : env n ≠ 0 := by
  simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using h

/-- A condition `e / n ∈ ℤ` includes `n ≠ 0`. -/
theorem PowerDerivativeLaws.env_ne_zero_of_int_div_condition (K : PowerDerivativeLaws I P) {e : Expr}
    (h : ConditionHoldsWithPowers I P env (.int (.app2 .mul e (.pow (.var n) (.int (-1)))))) : env n ≠ 0 := by
  obtain ⟨⟨-, -, -, h⟩, -⟩ := h
  rintro h0
  obtain ⟨-, k, hk, h⟩ | h := h
  · simp [evalWithPowers] at hk
    subst hk
    exact h (by norm_num) (by simpa [evalWithPowers] using h0)
  · exact K.ne_zero _ _ h (by simpa [evalWithPowers] using h0)

/-- `(m + 1) / n` is an integer if `(m + 1) / (2 n)` is. -/
theorem PowerDerivativeLaws.int_div_condition_of_int_div_two_mul (K : PowerDerivativeLaws I P) {e : Expr} (hn : env n ≠ 0)
    (h : ConditionHoldsWithPowers I P env (.int (.app2 .mul e (.pow (.app2 .mul (.int 2) (.var n)) (.int (-1)))))) :
    ConditionHoldsWithPowers I P env (.int (.app2 .mul e (.pow (.var n) (.int (-1))))) := by
  obtain ⟨⟨d, -⟩, k, hk⟩ := h
  have hk := (I.toInt?_eq _ _).1 hk
  simp only [evalWithPowers, Int.cast_one, Int.cast_neg, K.pow_neg_one, Int.cast_ofNat] at hk
  refine ⟨⟨d, trivial, trivial, .inl ⟨rfl, -1, by simp [evalWithPowers], fun _ => by simpa [evalWithPowers]⟩⟩,
    2 * k, (I.toInt?_eq _ _).2 ?_⟩
  simp only [evalWithPowers, Int.cast_one, Int.cast_neg, K.pow_neg_one]
  push_cast
  rw [← hk]
  field_simp

/-- `∫ F dx = (1/n) · (∫ H dy)[y = x ^ n]`, where `F = H(x ^ n) · x ^ (n - 1)`. -/
theorem substitutionHoldsForAllExponents_power (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (n : String)
    {x N : String} {cs : List Condition} {F H : Expr}
    (ho : (Expr.pow (.var x) (.var n)).occurs F = true)
    (hn : ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → env n ≠ 0)
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → env n ≠ 0 →
      ∀ v, P.powDefined v (env n) → EqualValuesUpToFactor I P (P.pow v (env n - 1)) (Function.update env x v)
        (Function.update env x (P.pow v (env n))) F H)
    (hnx : n ≠ x := by decide) (hNx : N ≠ x := by decide) (hnN : n ≠ N := by decide) :
    SubstitutionHoldsForAllExponents I P x cs F
      (.app2 .mul (.app2 .mul (.int 1) (.pow (.var n) (.int (-1)))) (.var N)) [(N, H)]
      [(N, .pow (.var x) (.var n))] := by
  refine substitutionHoldsForAllExponents_of_local fun env hcs t hd => ⟨(env n)⁻¹, env n * P.pow t (env n - 1), ?_⟩
  have hn0 := hn env hcs
  have hp : ∀ v, DefinedWithPowers I P (Function.update env x v) F → P.powDefined v (env n) := fun v hv => by
    simpa [DefinedWithPowers, evalWithPowers, hnx] using (definedWithPowers_of_occurs rfl F ho).1 hv
  have hv : ∀ v, evalWithPowers I P (Function.update env x v) (.pow (.var x) (.var n)) = P.pow v (env n) :=
    fun v => by simp [evalWithPowers, hnx]
  have ht := hp t hd.self_of_nhds
  have h1 : P.powDefined t (env n - 1) := K.defined_of_eq_add_int (-1) ht (by push_cast; ring)
  simp only [hv]
  refine ⟨hd.mono fun v hv => (definedWithPowers_of_occurs rfl F ho).1 hv, K.hasStrictDerivAt ht,
    mul_ne_zero hn0 (A.ne_zero _ _ h1), hd.mono fun v hv => (h env hcs hn0 v (hp v hv) hv).1, ?_,
    fun Φ v => ?_⟩
  · rw [(h env hcs hn0 t ht hd.self_of_nhds).2]
    field_simp
  · simp [DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, hnx, hNx, hnN, hn0, K.pow_neg_one]

end OSR.FractionalPower
