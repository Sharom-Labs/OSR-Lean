module

public import OSR.FractionalPower.Functions
public import OSR.HeadSemantics
public import OSR.Toolkit.TrigSubstitution
import OSR.Toolkit.SubstitutionRule

@[expose] public section

/-!
# An unknown function of a trigonometric or hyperbolic function

The facts `Step` for the rules `∫ U[T(φ)] W dx = κ (∫ Q U[δ y] dy)[y = T(φ) / δ]`, by the form of
`W`.  With `T' = σ C`: `W` is `C(φ)`, `C(φ) / T(φ)`, an odd power of `C(φ)`, or an odd power of
`C(φ) / T(φ)`.  With `T' = σ (1 + ρ T²)`: `W` is `1`, a multiple of `1 + ρ T(φ)²`, or a power of
`1 / T(φ)`.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} {x N m : String}
  {φ δe κe : Expr} {env : String → 𝕜} {a k δ κ : 𝕜}

/-! ### The functions -/

/-- A function whose derivative is continuous has strict derivatives. -/
theorem hasStrictDerivAt_of_twice_hasDerivAt {T T' T'' : 𝕜 → 𝕜} (h : ∀ u, HasDerivAt T (T' u) u)
    (h' : ∀ u, HasDerivAt T' (T'' u) u) (u : 𝕜) : HasStrictDerivAt T (T' u) u :=
  hasStrictDerivAt_of_hasDerivAt_of_continuousAt (.of_forall h) (h' u).continuousAt

namespace HasCofactorDerivative

theorem sin (A : TrigAndExpLaws I) : HasCofactorDerivative I.sin I.cos 1 1 (-1) where
  deriv u := by simpa using hasStrictDerivAt_of_twice_hasDerivAt A.sin A.cos u
  σ_ne := one_ne_zero
  sq u := by linear_combination A.sq u

theorem cos (A : TrigAndExpLaws I) : HasCofactorDerivative I.cos I.sin (-1) 1 (-1) where
  deriv u := by
    simpa using hasStrictDerivAt_of_twice_hasDerivAt (T' := fun u => -I.sin u) A.cos (fun u => (A.sin u).neg) u
  σ_ne := neg_ne_zero.2 one_ne_zero
  sq u := by linear_combination A.sq u

theorem sinh (A : TrigAndExpLaws I) : HasCofactorDerivative (I.fn .sinh) (I.fn .cosh) 1 1 1 where
  deriv u := by simpa using hasStrictDerivAt_of_twice_hasDerivAt A.sinh A.cosh u
  σ_ne := one_ne_zero
  sq u := by linear_combination A.hsq u

theorem cosh (A : TrigAndExpLaws I) : HasCofactorDerivative (I.fn .cosh) (I.fn .sinh) 1 (-1) 1 where
  deriv u := by simpa using hasStrictDerivAt_of_twice_hasDerivAt A.cosh A.sinh u
  σ_ne := one_ne_zero
  sq u := by linear_combination -A.hsq u

end HasCofactorDerivative

/-- `T = S / C` with `S' = C`, `C' = τ S`. -/
theorem HasQuadraticDerivativeOn.of_quotient {T S C : 𝕜 → 𝕜} {D : 𝕜 → Prop} {σ ρ τ μ : 𝕜}
    (hT : ∀ u, T u = S u * (C u)⁻¹) (hD : ∀ u, D u → C u ≠ 0)
    (hS : ∀ u, HasStrictDerivAt S (τ * C u) u) (hC : ∀ u, HasStrictDerivAt C (μ * S u) u)
    (h : ∀ u, σ * (C u ^ 2 + ρ * S u ^ 2) = τ * C u ^ 2 - μ * S u ^ 2)
    (h0 : ∀ u, σ * (C u ^ 2 + ρ * S u ^ 2) ≠ 0) : HasQuadraticDerivativeOn T D σ ρ := by
  have e : ∀ u, D u → σ * (1 + ρ * T u ^ 2) = σ * (C u ^ 2 + ρ * S u ^ 2) * ((C u)⁻¹) ^ 2 :=
    fun u hu => by
      have := hD u hu
      rw [hT]
      field_simp
  refine ⟨fun u hu => ?_, fun u hu => ?_⟩
  · have hc := hD u hu
    rw [e u hu, h, funext hT]
    refine ((hS u).mul ((hasStrictDerivAt_inv hc).comp u (hC u))).congr_deriv ?_
    simp only [Function.comp]
    field_simp
    ring
  · rw [e u hu]
    exact mul_ne_zero (h0 u) (pow_ne_zero 2 (inv_ne_zero (hD u hu)))

namespace HasQuadraticDerivativeOn

theorem tan (A : TrigAndExpLaws I) : HasQuadraticDerivativeOn I.tan I.tanDefined 1 1 :=
  .of_quotient A.tan_eq A.tan_ne (HasCofactorDerivative.sin A).deriv (HasCofactorDerivative.cos A).deriv
    (fun u => by ring) (fun u => by
      rw [show 1 * (I.cos u ^ 2 + 1 * I.sin u ^ 2) = 1 by linear_combination A.sq u]
      exact one_ne_zero)

theorem cot (A : TrigAndExpLaws I) : HasQuadraticDerivativeOn (I.fn .cot) (I.fnDefined .cot) (-1) 1 :=
  .of_quotient A.cot_eq A.cot_ne (HasCofactorDerivative.cos A).deriv (HasCofactorDerivative.sin A).deriv
    (fun u => by ring) (fun u => by
      rw [show -1 * (I.sin u ^ 2 + 1 * I.cos u ^ 2) = -1 by linear_combination -A.sq u]
      exact neg_ne_zero.2 one_ne_zero)

theorem tanh (A : TrigAndExpLaws I) : HasQuadraticDerivativeOn (I.fn .tanh) (I.fnDefined .tanh) 1 (-1) :=
  .of_quotient A.tanh_eq A.tanh_ne (HasCofactorDerivative.sinh A).deriv (HasCofactorDerivative.cosh A).deriv
    (fun u => by ring) (fun u => by
      rw [show 1 * (I.fn .cosh u ^ 2 + -1 * I.fn .sinh u ^ 2) = 1 by
        linear_combination A.hsq u]
      exact one_ne_zero)

theorem coth (A : TrigAndExpLaws I) : HasQuadraticDerivativeOn (I.fn .coth) (I.fnDefined .coth) 1 (-1) :=
  .of_quotient A.coth_eq A.coth_ne (HasCofactorDerivative.cosh A).deriv (HasCofactorDerivative.sinh A).deriv
    (fun u => by ring) (fun u => by
      rw [show 1 * (I.fn .sinh u ^ 2 + -1 * I.fn .cosh u ^ 2) = -1 by
        linear_combination -A.hsq u]
      exact neg_ne_zero.2 one_ne_zero)

end HasQuadraticDerivativeOn

theorem IsOpenMapAt.complex_sin (E : HeadInterpretation ℂ) (u : ℂ) :
    IsOpenMapAt (FieldInterpretation.complex.withHeadInterpretation E).sin u :=
  .complex Complex.hasDerivAt_sin (Complex.hasDerivAt_cos u) fun h h' => by
    have := Complex.sin_sq_add_cos_sq u
    rw [h, neg_eq_zero.1 h'] at this
    simp at this

theorem IsOpenMapAt.complex_cos (E : HeadInterpretation ℂ) (u : ℂ) :
    IsOpenMapAt (FieldInterpretation.complex.withHeadInterpretation E).cos u :=
  .complex Complex.hasDerivAt_cos (Complex.hasDerivAt_sin u).neg fun h h' => by
    have := Complex.sin_sq_add_cos_sq u
    rw [neg_eq_zero.1 h, neg_eq_zero.1 h'] at this
    simp at this

theorem IsOpenMapAt.complex_sinh (E : HeadInterpretation ℂ) (u : ℂ) :
    IsOpenMapAt ((FieldInterpretation.complex.withHeadInterpretation E).fn .sinh) u :=
  .complex Complex.hasDerivAt_sinh (Complex.hasDerivAt_cosh u) fun h h' => by
    have := Complex.cosh_sq_sub_sinh_sq u
    rw [h, h'] at this
    simp at this

theorem IsOpenMapAt.complex_cosh (E : HeadInterpretation ℂ) (u : ℂ) :
    IsOpenMapAt ((FieldInterpretation.complex.withHeadInterpretation E).fn .cosh) u :=
  .complex Complex.hasDerivAt_cosh (Complex.hasDerivAt_sinh u) fun h h' => by
    have := Complex.cosh_sq_sub_sinh_sq u
    rw [h, h'] at this
    simp at this

theorem IsOpenMapAt.real_sinh (E : HeadInterpretation ℝ) (u : ℝ) : IsOpenMapAt ((FieldInterpretation.real.withHeadInterpretation E).fn .sinh) u :=
  (HasCofactorDerivative.sinh (TrigAndExpLaws.realWithHeads E)).isOpenMapAt_of_cofactor_ne_zero (Real.cosh_pos u).ne'

/-! ### The factors -/

variable {o o₂ : UnaryOperation} {T C G : 𝕜 → 𝕜} {D : 𝕜 → Prop} {σ α β ρ : 𝕜} {W Q R p : Expr}

section Steps

variable (fr : TrigSubstitutionFrame I P env x N φ δe κe a k δ κ)
include fr

theorem TrigSubstitutionFrame.assignments_agree_and_scaled_variable_eq {v w : 𝕜} : AssignmentsAgreeExceptAt env (Function.update env x w) x N ∧
    δ * (Function.update env x (T (a + k * v) * δ⁻¹)) x = T (a + k * v) :=
  ⟨.update w, by rw [Function.update_self, mul_comm, inv_mul_cancel_right₀ fr.δ_ne]⟩

/-- `W = C(φ)`, where `T` is an open map wherever `W` is defined. -/
theorem TrigSubstitutionFrame.step_cofactor_of_open_on_domain (S : HasCofactorDerivative T C σ α β)
    (hW : ∀ E, DefinedWithPowers I P E W →
      IsOpenMapAt T (evalWithPowers I P E φ) ∧ evalWithPowers I P E W = C (evalWithPowers I P E φ)) (hκ : κ * σ * k = δ) :
    TrigIntegrandSubstitutionStep I P env x φ o T a k δ κ W (.int 1) := fun v _ h => by
  obtain ⟨hO, e⟩ := hW _ h
  rw [(fr.arg _ (.update v)).2, Function.update_self] at hO e
  refine ⟨_, S.deriv _, hO, trivial, ?_⟩
  have := fr.δ_ne
  rw [e, show evalWithPowers I P _ (.int 1) = ((1 : ℤ) : 𝕜) from rfl, Int.cast_one]
  field_simp
  linear_combination -C (a + k * v) * hκ

/-- `W = C(φ) / T(φ)`, where `T` is an open map wherever `W` is defined. -/
theorem TrigSubstitutionFrame.step_ratio_of_open_on_domain (K : PowerDerivativeLaws I P) (S : HasCofactorDerivative T C σ α β)
    (hW : ∀ E, DefinedWithPowers I P E W → IsOpenMapAt T (evalWithPowers I P E φ) ∧ T (evalWithPowers I P E φ) ≠ 0 ∧
      evalWithPowers I P E W = C (evalWithPowers I P E φ) * (T (evalWithPowers I P E φ))⁻¹)
    (hκ : κ * σ * k = 1) :
    TrigIntegrandSubstitutionStep I P env x φ o T a k δ κ W (.app2 .mul (.int 1) (.pow (.var x) (.int (-1)))) :=
  fun v _ h => by
  obtain ⟨hO, h0, e⟩ := hW _ h
  have hδ := fr.δ_ne
  rw [(fr.arg _ (.update v)).2, Function.update_self] at hO h0 e
  refine ⟨_, S.deriv _, hO, ⟨trivial, trivial, trivial, .inl ⟨rfl, -1, by simp [evalWithPowers], ?_⟩⟩, ?_⟩
  · intro _
    simp only [evalWithPowers, Function.update_self]
    exact mul_ne_zero h0 (inv_ne_zero hδ)
  · rw [e]
    simp only [evalWithPowers, Function.update_self, Int.cast_neg, Int.cast_one, K.pow_neg_one]
    field_simp
    linear_combination -C (a + k * v) * hκ

/-- `W = C(φ)`. -/
theorem TrigSubstitutionFrame.step_cofactor (S : HasCofactorDerivative T C σ α β) (hO : ∀ u, IsOpenMapAt T u)
    (hG : ∀ E e, evalWithPowers I P E (.app1 o₂ e) = C (evalWithPowers I P E e)) (hκ : κ * σ * k = δ) :
    TrigIntegrandSubstitutionStep I P env x φ o T a k δ κ (.app1 o₂ φ) (.int 1) :=
  fr.step_cofactor_of_open_on_domain S (fun _ _ => ⟨hO _, hG _ _⟩) hκ

/-- `W = C(φ) / T(φ)`. -/
theorem TrigSubstitutionFrame.step_ratio (K : PowerDerivativeLaws I P) (S : HasCofactorDerivative T C σ α β)
    (hO : ∀ u, IsOpenMapAt T u)
    (hG : ∀ E e, DefinedWithPowers I P E (.app1 o₂ e) →
      T (evalWithPowers I P E e) ≠ 0 ∧ evalWithPowers I P E (.app1 o₂ e) = C (evalWithPowers I P E e) * (T (evalWithPowers I P E e))⁻¹)
    (hκ : κ * σ * k = 1) :
    TrigIntegrandSubstitutionStep I P env x φ o T a k δ κ (.app1 o₂ φ)
      (.app2 .mul (.int 1) (.pow (.var x) (.int (-1)))) :=
  fr.step_ratio_of_open_on_domain K S (fun _ h => ⟨hO _, hG _ _ h⟩) hκ

/-- `W = 1`, `T' = σ (1 + ρ T²)`. -/
theorem TrigSubstitutionFrame.step_one_of_quadratic_derivative (K : PowerDerivativeLaws I P) (S : HasQuadraticDerivativeOn T D σ ρ)
    (hD : ∀ E e, DefinedWithPowers I P E (.app1 o e) → D (evalWithPowers I P E e))
    (hR : ∀ E, AssignmentsAgreeExceptAt env E x N → DefinedWithPowers I P E R ∧ evalWithPowers I P E R = 1 + ρ * (δ * E x) ^ 2)
    (hκ : κ * σ * k = δ) :
    TrigIntegrandSubstitutionStep I P env x φ o T a k δ κ (.int 1) (.app2 .mul (.int 1) (.pow R (.int (-1)))) :=
  fun v hT _ => by
  have hd := hD _ _ hT
  rw [(fr.arg _ (.update v)).2, Function.update_self] at hd
  obtain ⟨r, e⟩ := hR _ (.update (T (a + k * v) * δ⁻¹))
  rw [(fr.assignments_agree_and_scaled_variable_eq (w := 0)).2] at e
  have h0 := right_ne_zero_of_mul (S.ne _ hd)
  have hδ := fr.δ_ne
  refine ⟨_, S.deriv _ hd, S.isOpenMapAt_of_mem_domain hd, ⟨trivial, r, trivial, .inl ⟨rfl, -1, by simp [evalWithPowers],
    fun _ => by rwa [e]⟩⟩, ?_⟩
  simp only [evalWithPowers] at e ⊢
  rw [e]
  simp only [Int.cast_neg, Int.cast_one, K.pow_neg_one]
  field_simp
  linear_combination -hκ

/-- `W = μ (1 + ρ T(φ)²)`. -/
theorem TrigSubstitutionFrame.step_one_add_mul_trig_sq {μ : 𝕜} (S : HasQuadraticDerivativeOn T D σ ρ)
    (hD : ∀ E e, DefinedWithPowers I P E (.app1 o e) → D (evalWithPowers I P E e))
    (hW : ∀ E, DefinedWithPowers I P E W → D (evalWithPowers I P E φ) →
      evalWithPowers I P E W = μ * (1 + ρ * T (evalWithPowers I P E φ) ^ 2))
    (hκ : κ * σ * k = μ * δ) : TrigIntegrandSubstitutionStep I P env x φ o T a k δ κ W (.int 1) := fun v hT hw => by
  have hd := hD _ _ hT
  have e := hW _ hw hd
  rw [(fr.arg _ (.update v)).2, Function.update_self] at hd e
  have hδ := fr.δ_ne
  refine ⟨_, S.deriv _ hd, S.isOpenMapAt_of_mem_domain hd, trivial, ?_⟩
  rw [e, show evalWithPowers I P _ (.int 1) = ((1 : ℤ) : 𝕜) from rfl, Int.cast_one]
  field_simp
  linear_combination -(1 + ρ * T (a + k * v) ^ 2) * hκ

/-- `G(φ) ^ n` with an integer `n`, where it is defined. -/
theorem TrigSubstitutionFrame.evalWithPowers_trig_pow_integer_parameter (K : PowerDerivativeLaws I P) {n : ℤ} (h₁ : m ≠ x) (hn : env m = n)
    (hG : ∀ E e, evalWithPowers I P E (.app1 o₂ e) = G (evalWithPowers I P E e)) {v : 𝕜}
    (h : DefinedWithPowers I P (Function.update env x v) (.pow (.app1 o₂ φ) (.var m))) :
    G (a + k * v) ≠ 0 ∧
      evalWithPowers I P (Function.update env x v) (.pow (.app1 o₂ φ) (.var m)) = G (a + k * v) ^ n := by
  have hv : evalWithPowers I P (Function.update env x v) (.app1 o₂ φ) = G (a + k * v) := by
    rw [hG, (fr.arg _ (.update v)).2, Function.update_self]
  obtain ⟨-, -, h | h⟩ := h
  · exact absurd h.1 (by simp [Expr.closed])
  · have := K.ne_zero _ _ h
    rw [hv] at this
    refine ⟨this, ?_⟩
    rw [show evalWithPowers I P _ (.pow (.app1 o₂ φ) (.var m)) = P.pow (evalWithPowers I P _ (.app1 o₂ φ))
      (Function.update env x v m) from rfl, hv, Function.update_of_ne h₁, hn, K.pow_int]

/-- `x ^ n` at `x = T / δ`. -/
theorem TrigSubstitutionFrame.evalWithPowers_variable_pow_integer_parameter (K : PowerDerivativeLaws I P) {n : ℤ} (h₁ : m ≠ x) (hn : env m = n) {t : 𝕜}
    (h0 : t ≠ 0) :
    DefinedWithPowers I P (Function.update env x (t * δ⁻¹)) (.pow (.var x) (.var m)) ∧
      evalWithPowers I P (Function.update env x (t * δ⁻¹)) (.pow (.var x) (.var m)) =
        t ^ n * (δ ^ n)⁻¹ := by
  have hy : t * δ⁻¹ ≠ 0 := mul_ne_zero h0 (inv_ne_zero fr.δ_ne)
  simp only [DefinedWithPowers, evalWithPowers, Function.update_self, Function.update_of_ne h₁, hn, K.pow_int,
    mul_zpow, inv_zpow]
  exact ⟨⟨trivial, trivial, .inr (K.int_defined _ _ hy)⟩, trivial⟩

/-- `W = T(φ) ^ (-n)`, `T' = σ (1 + ρ T²)`. -/
theorem TrigSubstitutionFrame.step_trig_neg_pow (K : PowerDerivativeLaws I P) (S : HasQuadraticDerivativeOn T D σ ρ) {n : ℤ}
    (h₁ : m ≠ x) (hn : env m = n)
    (hD : ∀ E e, DefinedWithPowers I P E (.app1 o e) → D (evalWithPowers I P E e))
    (hG : ∀ E e, evalWithPowers I P E (.app1 o₂ e) = (T (evalWithPowers I P E e))⁻¹)
    (hR : ∀ E, AssignmentsAgreeExceptAt env E x N → DefinedWithPowers I P E R ∧ evalWithPowers I P E R = 1 + ρ * (δ * E x) ^ 2)
    (hκ : κ * σ * k = δ * (δ ^ n)⁻¹) :
    TrigIntegrandSubstitutionStep I P env x φ o T a k δ κ (.pow (.app1 o₂ φ) (.var m))
      (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var x) (.var m)) R) (.int (-1)))) :=
  fun v hT hW => by
  have hd := hD _ _ hT
  rw [(fr.arg _ (.update v)).2, Function.update_self] at hd
  obtain ⟨hg, eW⟩ := fr.evalWithPowers_trig_pow_integer_parameter K (G := fun u => (T u)⁻¹) h₁ hn hG hW
  have ht : T (a + k * v) ≠ 0 := fun h => hg (by simp only [h, inv_zero])
  obtain ⟨r, e⟩ := hR _ (.update (T (a + k * v) * δ⁻¹))
  rw [(fr.assignments_agree_and_scaled_variable_eq (w := 0)).2] at e
  obtain ⟨dy, ey⟩ := fr.evalWithPowers_variable_pow_integer_parameter K h₁ hn ht
  have h0 := right_ne_zero_of_mul (S.ne _ hd)
  have hδ := fr.δ_ne
  have hδn := zpow_ne_zero n hδ
  have htn := zpow_ne_zero n ht
  have eM : evalWithPowers I P (Function.update env x (T (a + k * v) * δ⁻¹))
      (.app2 .mul (.pow (.var x) (.var m)) R) =
        T (a + k * v) ^ n * (δ ^ n)⁻¹ * (1 + ρ * T (a + k * v) ^ 2) := congrArg₂ (· * ·) ey e
  refine ⟨_, S.deriv _ hd, S.isOpenMapAt_of_mem_domain hd, ⟨trivial, ⟨dy, r⟩, trivial, .inl ⟨rfl, -1,
    by simp [evalWithPowers], fun _ => ?_⟩⟩, ?_⟩
  · rw [eM]
    exact mul_ne_zero (mul_ne_zero htn (inv_ne_zero hδn)) h0
  · rw [eW, show evalWithPowers I P _ (.app2 .mul (.int 1) (.pow _ (.int (-1)))) =
      ((1 : ℤ) : 𝕜) * P.pow (evalWithPowers I P _ _) ((-1 : ℤ) : 𝕜) from rfl, eM]
    simp only [Int.cast_neg, Int.cast_one, K.pow_neg_one, inv_zpow]
    field_simp at hκ ⊢
    linear_combination -hκ

omit fr in
/-- An odd power of `c` in terms of `c ^ 2`. -/
theorem zpow_two_mul_add_one_eq {c : 𝕜} (j : ℤ) : c ^ (2 * j + 1) = (c ^ 2) ^ j * c := by
  by_cases hc : c = 0
  · subst hc
    rw [zero_zpow _ (by omega), mul_zero]
  · rw [zpow_add_one₀ hc, zpow_mul]
    norm_cast

/-- `W = C(φ) ^ (2 j + 1)`, where `W` is a power of `G(φ)`. -/
theorem TrigSubstitutionFrame.step_cofactor_odd_pow (K : PowerDerivativeLaws I P) (S : HasCofactorDerivative T C σ α β) {n j : ℤ}
    (h₁ : m ≠ x) (hn : env m = n)
    (hG : ∀ E e, evalWithPowers I P E (.app1 o₂ e) = G (evalWithPowers I P E e))
    (hC : ∀ u, G u ≠ 0 → C u ≠ 0 ∧ G u ^ n = C u ^ (2 * j + 1))
    (hR : ∀ E, AssignmentsAgreeExceptAt env E x N → DefinedWithPowers I P E R ∧ evalWithPowers I P E R = α + β * (δ * E x) ^ 2)
    (hp : ConstantValue I P env x N p (j : 𝕜)) (hκ : κ * σ * k = δ) :
    TrigIntegrandSubstitutionStep I P env x φ o T a k δ κ (.pow (.app1 o₂ φ) (.var m)) (.pow R p) := fun v _ hW => by
  obtain ⟨hg, eW⟩ := fr.evalWithPowers_trig_pow_integer_parameter K h₁ hn hG hW
  obtain ⟨hc, eC⟩ := hC _ hg
  obtain ⟨r, e⟩ := hR _ (.update (T (a + k * v) * δ⁻¹))
  rw [(fr.assignments_agree_and_scaled_variable_eq (w := 0)).2, ← S.sq] at e
  obtain ⟨dp, ep⟩ := hp _ (.update (T (a + k * v) * δ⁻¹))
  have hδ := fr.δ_ne
  refine ⟨_, S.deriv _, S.isOpenMapAt_of_cofactor_ne_zero hc, ⟨r, dp, .inr ?_⟩, ?_⟩
  · rw [e, ep]
    exact K.int_defined _ _ (pow_ne_zero 2 hc)
  · rw [eW, eC, show evalWithPowers I P _ (.pow R p) = P.pow (evalWithPowers I P _ R) (evalWithPowers I P _ p) from rfl, e, ep,
      K.pow_int, zpow_two_mul_add_one_eq]
    field_simp
    linear_combination -hκ

/-- `W = (C(φ) / T(φ)) ^ n` with `n = 2 j + 1`. -/
theorem TrigSubstitutionFrame.step_ratio_odd_pow (K : PowerDerivativeLaws I P) (S : HasCofactorDerivative T C σ α β) {n j : ℤ}
    (h₁ : m ≠ x) (hn : env m = n)
    (hG : ∀ E e, evalWithPowers I P E (.app1 o₂ e) = C (evalWithPowers I P E e) * (T (evalWithPowers I P E e))⁻¹)
    (hj : n = 2 * j + 1)
    (hR : ∀ E, AssignmentsAgreeExceptAt env E x N → DefinedWithPowers I P E R ∧ evalWithPowers I P E R = α + β * (δ * E x) ^ 2)
    (hp : ConstantValue I P env x N p (j : 𝕜)) (hκ : κ * σ * k = δ * (δ ^ n)⁻¹) :
    TrigIntegrandSubstitutionStep I P env x φ o T a k δ κ (.pow (.app1 o₂ φ) (.var m))
      (.app2 .mul (.pow R p) (.pow (.pow (.var x) (.var m)) (.int (-1)))) := fun v _ hW => by
  obtain ⟨hg, eW⟩ := fr.evalWithPowers_trig_pow_integer_parameter K (G := fun u => C u * (T u)⁻¹) h₁ hn hG hW
  have hc := left_ne_zero_of_mul hg
  have ht : T (a + k * v) ≠ 0 := fun h => right_ne_zero_of_mul hg (by rw [h, inv_zero])
  obtain ⟨r, e⟩ := hR _ (.update (T (a + k * v) * δ⁻¹))
  rw [(fr.assignments_agree_and_scaled_variable_eq (w := 0)).2, ← S.sq] at e
  obtain ⟨dp, ep⟩ := hp _ (.update (T (a + k * v) * δ⁻¹))
  obtain ⟨dy, ey⟩ := fr.evalWithPowers_variable_pow_integer_parameter K h₁ hn ht
  have hδ := fr.δ_ne
  have hδn := zpow_ne_zero n hδ
  have htn := zpow_ne_zero n ht
  refine ⟨_, S.deriv _, S.isOpenMapAt_of_cofactor_ne_zero hc, ⟨⟨r, dp, .inr ?_⟩, dy, trivial, .inl ⟨rfl, -1,
    by simp [evalWithPowers], fun _ => ?_⟩⟩, ?_⟩
  · rw [e, ep]
    exact K.int_defined _ _ (pow_ne_zero 2 hc)
  · rw [ey]
    exact mul_ne_zero htn (inv_ne_zero hδn)
  · have hcn : C (a + k * v) ^ n = (C (a + k * v) ^ 2) ^ j * C (a + k * v) := by rw [hj, zpow_two_mul_add_one_eq]
    rw [eW, show evalWithPowers I P _ (.app2 .mul (.pow R p) (.pow _ (.int (-1)))) =
      P.pow (evalWithPowers I P _ R) (evalWithPowers I P _ p) * P.pow (evalWithPowers I P _ _) ((-1 : ℤ) : 𝕜) from rfl, e, ep,
      ey, K.pow_int, mul_zpow, hcn, inv_zpow]
    simp only [Int.cast_neg, Int.cast_one, K.pow_neg_one]
    field_simp at hκ ⊢
    linear_combination -hκ

end Steps

/-! ### The forms of `α + β δ² x²` and of the exponents -/

theorem definedWithPowers_square {E : String → 𝕜} {e : Expr} (h : DefinedWithPowers I P E e) :
    DefinedWithPowers I P E (.pow e (.int 2)) :=
  ⟨h, trivial, .inl ⟨rfl, 2, by simp [evalWithPowers], fun h => absurd h (by decide)⟩⟩

/-- `z + δ² x²`, where `α` is `z`. -/
theorem ConstantValue.quadratic (K : PowerDerivativeLaws I P) (h : ConstantValue I P env x N δe δ) {z : ℤ}
    (hz : (z : 𝕜) = α) (E : String → 𝕜) (hE : AssignmentsAgreeExceptAt env E x N) :
    DefinedWithPowers I P E (.app2 .add (.int z) (.app2 .mul (.pow δe (.int 2)) (.pow (.var x) (.int 2)))) ∧
      evalWithPowers I P E (.app2 .add (.int z) (.app2 .mul (.pow δe (.int 2)) (.pow (.var x) (.int 2)))) =
        α + 1 * (δ * E x) ^ 2 := by
  refine ⟨⟨trivial, definedWithPowers_square (h E hE).1, definedWithPowers_square trivial⟩, ?_⟩
  simp only [evalWithPowers, (h E hE).2, Int.cast_ofNat, K.pow_two, hz]
  ring

/-- `z - δ² x²`, where `α` is `z`. -/
theorem ConstantValue.evalWithPowers_sub_sq_scaled_variable (K : PowerDerivativeLaws I P) (h : ConstantValue I P env x N δe δ) {z : ℤ}
    (hz : (z : 𝕜) = α) (E : String → 𝕜) (hE : AssignmentsAgreeExceptAt env E x N) :
    DefinedWithPowers I P E (.app2 .add (.int z) (.app2 .mul (.app2 .mul (.int (-1)) (.pow δe (.int 2)))
        (.pow (.var x) (.int 2)))) ∧
      evalWithPowers I P E (.app2 .add (.int z) (.app2 .mul (.app2 .mul (.int (-1)) (.pow δe (.int 2)))
        (.pow (.var x) (.int 2)))) = α + -1 * (δ * E x) ^ 2 := by
  refine ⟨⟨trivial, ⟨trivial, definedWithPowers_square (h E hE).1⟩, definedWithPowers_square trivial⟩, ?_⟩
  simp only [evalWithPowers, (h E hE).2, Int.cast_ofNat, K.pow_two, Int.cast_neg, Int.cast_one, hz]
  ring

/-- The exponent `(n - 1) / 2`. -/
def halfPred (m : String) : Expr :=
  .app2 .mul (.app2 .add (.var m) (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))

/-- `n = 2 j + 1`, if `(n - 1) / 2` is an integer `j`. -/
theorem exists_odd_int_eq_parameter (K : PowerDerivativeLaws I P) (h : ConditionHoldsWithPowers I P env (.int (halfPred m))) :
    ∃ j : ℤ, env m = ((2 * j + 1 : ℤ) : 𝕜) := by
  obtain ⟨-, j, hj⟩ := h
  refine ⟨j, ?_⟩
  have := (I.toInt?_eq _ _).1 hj
  simp only [halfPred, evalWithPowers, Int.cast_neg, Int.cast_one, K.pow_neg_one, Int.cast_ofNat] at this
  push_cast
  rw [← this]
  field_simp
  ring

theorem ConstantValue.halfPred (K : PowerDerivativeLaws I P) (h₁ : m ≠ x) (h₂ : m ≠ N) {j : ℤ}
    (h : env m = ((2 * j + 1 : ℤ) : 𝕜)) : ConstantValue I P env x N (FractionalPower.halfPred m) (j : 𝕜) := fun E hE => by
  refine ⟨⟨⟨trivial, trivial, trivial⟩, trivial, trivial, .inl ⟨rfl, -1, by simp [evalWithPowers], by
    simp [evalWithPowers]⟩⟩, ?_⟩
  simp only [FractionalPower.halfPred, evalWithPowers, hE m h₁ h₂, h, Int.cast_neg, Int.cast_one,
    K.pow_neg_one, Int.cast_ofNat]
  push_cast
  field_simp
  ring

/-- `(-n - 1) / 2 = -j - 1`. -/
theorem ConstantValue.halfPred_neg (K : PowerDerivativeLaws I P) (h₁ : m ≠ x) (h₂ : m ≠ N) {j : ℤ}
    (h : env m = ((2 * j + 1 : ℤ) : 𝕜)) :
    ConstantValue I P env x N (.app2 .mul (.app2 .add (.app2 .mul (.int (-1)) (.var m))
      (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) ((-j - 1 : ℤ) : 𝕜) :=
  fun E hE => by
  refine ⟨⟨⟨⟨trivial, trivial⟩, trivial, trivial⟩, trivial, trivial,
    .inl ⟨rfl, -1, by simp [evalWithPowers], by simp [evalWithPowers]⟩⟩, ?_⟩
  simp only [evalWithPowers, hE m h₁ h₂, h, Int.cast_neg, Int.cast_one, K.pow_neg_one, Int.cast_ofNat]
  push_cast
  field_simp
  ring

/-! ### Reciprocals and squares of the functions -/

theorem TrigAndExpLaws.cot_eq_tan_inv (A : TrigAndExpLaws I) (u : 𝕜) : I.fn .cot u = (I.tan u)⁻¹ := by
  rw [A.cot_eq, A.tan_eq, mul_inv, inv_inv, mul_comm]

theorem TrigAndExpLaws.tan_eq_cot_inv (A : TrigAndExpLaws I) (u : 𝕜) : I.tan u = (I.fn .cot u)⁻¹ := by
  rw [A.cot_eq_tan_inv, inv_inv]

theorem TrigAndExpLaws.coth_eq_tanh_inv (A : TrigAndExpLaws I) (u : 𝕜) : I.fn .coth u = (I.fn .tanh u)⁻¹ := by
  rw [A.coth_eq, A.tanh_eq, mul_inv, inv_inv, mul_comm]

theorem TrigAndExpLaws.tanh_eq_coth_inv (A : TrigAndExpLaws I) (u : 𝕜) : I.fn .tanh u = (I.fn .coth u)⁻¹ := by
  rw [A.coth_eq_tanh_inv, inv_inv]

theorem evalWithPowers_square (K : PowerDerivativeLaws I P) (E : String → 𝕜) (e : Expr) :
    evalWithPowers I P E (.pow e (.int 2)) = evalWithPowers I P E e ^ 2 := by
  simp only [evalWithPowers, Int.cast_ofNat, K.pow_two]

theorem evalWithPowers_square_inv (K : PowerDerivativeLaws I P) (E : String → 𝕜) (e : Expr) :
    evalWithPowers I P E (.pow (.pow e (.int 2)) (.int (-1))) = (evalWithPowers I P E e ^ 2)⁻¹ := by
  simp only [evalWithPowers, Int.cast_ofNat, K.pow_two, Int.cast_neg, Int.cast_one, K.pow_neg_one]

section Squares

variable (A : TrigAndExpLaws I) (K : PowerDerivativeLaws I P) (E : String → 𝕜)
include A K

theorem TrigAndExpLaws.evalWithPowers_inv_cos_sq_eq_one_add_tan_sq (_ : DefinedWithPowers I P E (.pow (.pow (.app1 .cos φ) (.int 2))
    (.int (-1)))) (h : I.tanDefined (evalWithPowers I P E φ)) :
    evalWithPowers I P E (.pow (.pow (.app1 .cos φ) (.int 2)) (.int (-1))) =
      1 * (1 + 1 * I.tan (evalWithPowers I P E φ) ^ 2) := by
  have hc := A.tan_ne _ h
  rw [evalWithPowers_square_inv K, show evalWithPowers I P E (.app1 .cos φ) = I.cos _ from rfl, A.tan_eq]
  field_simp
  linear_combination -A.sq (evalWithPowers I P E φ)

theorem TrigAndExpLaws.evalWithPowers_sec_sq_eq_one_add_tan_sq (_ : DefinedWithPowers I P E (.pow (.app1 .sec φ) (.int 2)))
    (h : I.tanDefined (evalWithPowers I P E φ)) :
    evalWithPowers I P E (.pow (.app1 .sec φ) (.int 2)) = 1 * (1 + 1 * I.tan (evalWithPowers I P E φ) ^ 2) := by
  have hc := A.tan_ne _ h
  rw [evalWithPowers_square K, show evalWithPowers I P E (.app1 .sec φ) = I.fn .sec _ from rfl, A.sec_eq, A.tan_eq]
  field_simp
  linear_combination -A.sq (evalWithPowers I P E φ)

theorem TrigAndExpLaws.evalWithPowers_inv_sin_sq_eq_one_add_cot_sq (_ : DefinedWithPowers I P E (.pow (.pow (.app1 .sin φ) (.int 2))
    (.int (-1)))) (h : I.fnDefined .cot (evalWithPowers I P E φ)) :
    evalWithPowers I P E (.pow (.pow (.app1 .sin φ) (.int 2)) (.int (-1))) =
      1 * (1 + 1 * I.fn .cot (evalWithPowers I P E φ) ^ 2) := by
  have hc := A.cot_ne _ h
  rw [evalWithPowers_square_inv K, show evalWithPowers I P E (.app1 .sin φ) = I.sin _ from rfl, A.cot_eq]
  field_simp
  linear_combination -A.sq (evalWithPowers I P E φ)

theorem TrigAndExpLaws.evalWithPowers_csc_sq_eq_one_add_cot_sq (_ : DefinedWithPowers I P E (.pow (.app1 .csc φ) (.int 2)))
    (h : I.fnDefined .cot (evalWithPowers I P E φ)) :
    evalWithPowers I P E (.pow (.app1 .csc φ) (.int 2)) =
      1 * (1 + 1 * I.fn .cot (evalWithPowers I P E φ) ^ 2) := by
  have hc := A.cot_ne _ h
  rw [evalWithPowers_square K, show evalWithPowers I P E (.app1 .csc φ) = I.fn .csc _ from rfl, A.csc_eq, A.cot_eq]
  field_simp
  linear_combination -A.sq (evalWithPowers I P E φ)

theorem TrigAndExpLaws.evalWithPowers_sech_sq_eq_one_sub_tanh_sq (_ : DefinedWithPowers I P E (.pow (.app1 .sech φ) (.int 2)))
    (h : I.fnDefined .tanh (evalWithPowers I P E φ)) :
    evalWithPowers I P E (.pow (.app1 .sech φ) (.int 2)) =
      1 * (1 + -1 * I.fn .tanh (evalWithPowers I P E φ) ^ 2) := by
  have hc := A.tanh_ne _ h
  rw [evalWithPowers_square K, show evalWithPowers I P E (.app1 .sech φ) = I.fn .sech _ from rfl, A.sech_eq,
    A.tanh_eq]
  field_simp
  linear_combination -A.hsq (evalWithPowers I P E φ)

theorem TrigAndExpLaws.evalWithPowers_csch_sq_eq_coth_sq_sub_one (_ : DefinedWithPowers I P E (.pow (.app1 .csch φ) (.int 2)))
    (h : I.fnDefined .coth (evalWithPowers I P E φ)) :
    evalWithPowers I P E (.pow (.app1 .csch φ) (.int 2)) =
      -1 * (1 + -1 * I.fn .coth (evalWithPowers I P E φ) ^ 2) := by
  have hc := A.coth_ne _ h
  rw [evalWithPowers_square K, show evalWithPowers I P E (.app1 .csch φ) = I.fn .csch _ from rfl, A.csch_eq,
    A.coth_eq]
  field_simp
  linear_combination -A.hsq (evalWithPowers I P E φ)

end Squares

end OSR.FractionalPower
