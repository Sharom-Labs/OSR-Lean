module

public import OSR.FractionalPower.Functions
public import OSR.HeadSemantics
public import OSR.Toolkit.TrigSubstitution
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.TrigUnknown

@[expose] public section

/-!
# An unknown function of sin, cos, or cosh, away from the zeros of the derivative

Over ℝ, `∫ U[sin φ] cos φ dx = κ (∫ U[δ y] dy)[y = sin φ / δ]` can fail where `cos φ = 0`: there
`U` may be defined on the values of the sine alone, and then `U[δ y]` is not defined around
`y = ±1 / δ`.  The rules of this form leave out the zeros of the derivative `C(φ)` of `T(φ)`
(`CalculusRule.excluded`).  `isolated_and_substitutionHolds_arbitrary_function_mul` and `substitution_holds_for_unknown_function_away_from_cofactor_zeros` prove both parts of such a statement:
the points are isolated, and the rule holds away from them.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} {x N U : String}
  {cs : List Condition} {F F' G φ δe κe W Q e : Expr} {es : List Expr}
  {ints subs : List (String × Expr)}

/-- The statement depends on the integrand through its values and where it is defined. -/
theorem substitutionHoldsForAllExponents_congr (hd : ∀ E, DefinedWithPowers I P E F ↔ DefinedWithPowers I P E F')
    (hv : ∀ E, evalWithPowers I P E F = evalWithPowers I P E F') (h : SubstitutionHoldsForAllExponents I P x cs F G ints subs) :
    SubstitutionHoldsForAllExponents I P x cs F' G ints subs := by
  simpa only [SubstitutionHoldsForAllExponents, hd, hv] using h

theorem substitutionHoldsForAllExponents_excludedExpressionsNonzero_mul
    (h : SubstitutionHoldsForAllExponents I P x cs (.app2 .mul F (undefinedAtZerosOf W es)) G ints subs) :
    SubstitutionHoldsForAllExponents I P x cs (undefinedAtZerosOf (.app2 .mul F W) es) G ints subs := by
  refine substitutionHoldsForAllExponents_congr (fun E => ?_) (fun E => ?_) h
  · simp only [DefinedWithPowers, definedWithPowers_excludedExpressionsNonzero, and_assoc]
  · rw [evalWithPowers_excludedExpressionsNonzero, show evalWithPowers I P E (.app2 .mul F (undefinedAtZerosOf W es)) =
      evalWithPowers I P E F * evalWithPowers I P E (undefinedAtZerosOf W es) from rfl, evalWithPowers_excludedExpressionsNonzero]
    rfl

/-- The zeros of `C(a + k x)` are isolated, if `C' = μ T` and `T ≠ 0` where `C = 0`. -/
theorem excludedPointsAreIsolatedForAllExponents_of_hasCofactorDerivative {o₁ : UnaryOperation} {T C : 𝕜 → 𝕜} {μ α β : 𝕜}
    (S : HasCofactorDerivative C T μ α β) (h0 : ∀ u, C u = 0 → T u ≠ 0)
    (hC : ∀ E e, evalWithPowers I P E (.app1 o₁ e) = C (evalWithPowers I P E e))
    (hD : ∀ E e, DefinedWithPowers I P E e → DefinedWithPowers I P E (.app1 o₁ e))
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → ∃ a k δ κ : 𝕜,
      TrigSubstitutionFrame I P env x N φ δe κe a k δ κ) : ExcludedPointsAreIsolatedForAllExponents I P x cs F [.app1 o₁ φ] := by
  intro env hcs t _ e he
  obtain rfl := List.mem_singleton.1 he
  obtain ⟨a, k, δ, κ, fr⟩ := h env hcs
  have hl := (hasStrictDerivAt_affine a k t).hasDerivAt
  have := eventually_ne_zero_of_hasDerivAt ((S.deriv (a + k * t)).hasDerivAt.comp t hl) fun h =>
    mul_ne_zero (mul_ne_zero S.σ_ne (h0 _ h)) fr.k_ne
  refine this.mono fun v hv => ⟨hD _ _ (fr.arg _ (.update v)).1, ?_⟩
  rw [hC, (fr.arg _ (.update v)).2, Function.update_self]
  exact hv

variable {o o₁ : UnaryOperation} {T C : 𝕜 → 𝕜} {σ μ α β α' β' : 𝕜}

/-- `∫ U[T(φ)] W dx = κ · (∫ U[δ y] dy)[y = T(φ) / δ]`, away from the zeros of `C(φ)`. -/
theorem isolated_and_substitutionHolds_arbitrary_function_mul (K : PowerDerivativeLaws I P) (S : HasCofactorDerivative C T μ α β)
    (h0 : ∀ u, C u = 0 → T u ≠ 0) (hT : ∀ E e, evalWithPowers I P E (.app1 o e) = T (evalWithPowers I P E e))
    (hC : ∀ E e, evalWithPowers I P E (.app1 o₁ e) = C (evalWithPowers I P E e))
    (hD : ∀ E e, DefinedWithPowers I P E e → DefinedWithPowers I P E (.app1 o₁ e)) (hNx : N ≠ x)
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → ∃ a k δ κ : 𝕜,
      TrigSubstitutionFrame I P env x N φ δe κe a k δ κ ∧
        TrigIntegrandSubstitutionStep I P env x φ o T a k δ κ (undefinedAtZerosOf W [.app1 o₁ φ]) (.int 1)) :
    ExcludedPointsAreIsolatedForAllExponents I P x cs (.app2 .mul (.fn U (.args [.app1 o φ])) W) [.app1 o₁ φ] ∧
      SubstitutionHoldsForAllExponents I P x cs
        (undefinedAtZerosOf (.app2 .mul (.fn U (.args [.app1 o φ])) W) [.app1 o₁ φ])
        (.app2 .mul κe (.var N)) [(N, .fn U (.args [.app2 .mul δe (.var x)]))]
        [(N, .app2 .mul (.app1 o φ) (.pow δe (.int (-1))))] :=
  ⟨excludedPointsAreIsolatedForAllExponents_of_hasCofactorDerivative S h0 hC hD fun env hcs =>
      let ⟨a, k, δ, κ, fr, _⟩ := h env hcs
      ⟨a, k, δ, κ, fr⟩,
    substitutionHoldsForAllExponents_excludedExpressionsNonzero_mul (substitutionHoldsForAllExponents_arbitrary_function_mul_derivative_factor K hT hNx h)⟩

/-- `∫ U[T(φ)] W dx = κ · (∫ Q U[δ y] dy)[y = T(φ) / δ]`, away from the zeros of `C(φ)`. -/
theorem substitution_holds_for_unknown_function_away_from_cofactor_zeros (K : PowerDerivativeLaws I P) (S : HasCofactorDerivative C T μ α β)
    (h0 : ∀ u, C u = 0 → T u ≠ 0) (hT : ∀ E e, evalWithPowers I P E (.app1 o e) = T (evalWithPowers I P E e))
    (hC : ∀ E e, evalWithPowers I P E (.app1 o₁ e) = C (evalWithPowers I P E e))
    (hD : ∀ E e, DefinedWithPowers I P E e → DefinedWithPowers I P E (.app1 o₁ e)) (hNx : N ≠ x)
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → ∃ a k δ κ : 𝕜,
      TrigSubstitutionFrame I P env x N φ δe κe a k δ κ ∧
        TrigIntegrandSubstitutionStep I P env x φ o T a k δ κ (undefinedAtZerosOf W [.app1 o₁ φ]) Q) :
    ExcludedPointsAreIsolatedForAllExponents I P x cs (.app2 .mul (.fn U (.args [.app1 o φ])) W) [.app1 o₁ φ] ∧
      SubstitutionHoldsForAllExponents I P x cs
        (undefinedAtZerosOf (.app2 .mul (.fn U (.args [.app1 o φ])) W) [.app1 o₁ φ])
        (.app2 .mul κe (.var N))
        [(N, .app2 .mul Q (.fn U (.args [.app2 .mul δe (.var x)])))]
        [(N, .app2 .mul (.app1 o φ) (.pow δe (.int (-1))))] :=
  ⟨excludedPointsAreIsolatedForAllExponents_of_hasCofactorDerivative S h0 hC hD fun env hcs =>
      let ⟨a, k, δ, κ, fr, _⟩ := h env hcs
      ⟨a, k, δ, κ, fr⟩,
    substitutionHoldsForAllExponents_excludedExpressionsNonzero_mul (substitutionHoldsForAllExponents_arbitrary_function_mul_changing_factor K hT hNx h)⟩

section Steps

variable {env : String → 𝕜} {a k δ κ : 𝕜} (fr : TrigSubstitutionFrame I P env x N φ δe κe a k δ κ)
include fr

/-- `W = C(φ)`, away from its zeros. -/
theorem TrigSubstitutionFrame.step_cofactor_away_from_zeros (S : HasCofactorDerivative T C σ α β)
    (hC : ∀ E e, evalWithPowers I P E (.app1 o₁ e) = C (evalWithPowers I P E e)) (hκ : κ * σ * k = δ) :
    TrigIntegrandSubstitutionStep I P env x φ o T a k δ κ (undefinedAtZerosOf (.app1 o₁ φ) [.app1 o₁ φ]) (.int 1) :=
  fr.step_cofactor_of_open_on_domain S (fun E h => by
    have h := ((definedWithPowers_excludedExpressionsNonzero I P E _ _).1 h).2 _ (List.mem_singleton_self _)
    rw [hC] at h
    exact ⟨S.isOpenMapAt_of_cofactor_ne_zero h.2, by rw [evalWithPowers_excludedExpressionsNonzero, hC]⟩) hκ

/-- `W = C(φ) / T(φ)`, away from the zeros of `C(φ)`. -/
theorem TrigSubstitutionFrame.step_ratio_away_from_zeros {o₂ : UnaryOperation} (K : PowerDerivativeLaws I P) (S : HasCofactorDerivative T C σ α β)
    (hC : ∀ E e, evalWithPowers I P E (.app1 o₁ e) = C (evalWithPowers I P E e))
    (hG : ∀ E e, DefinedWithPowers I P E (.app1 o₂ e) →
      T (evalWithPowers I P E e) ≠ 0 ∧ evalWithPowers I P E (.app1 o₂ e) = C (evalWithPowers I P E e) * (T (evalWithPowers I P E e))⁻¹)
    (hκ : κ * σ * k = 1) :
    TrigIntegrandSubstitutionStep I P env x φ o T a k δ κ (undefinedAtZerosOf (.app1 o₂ φ) [.app1 o₁ φ])
      (.app2 .mul (.int 1) (.pow (.var x) (.int (-1)))) :=
  fr.step_ratio_of_open_on_domain K S (fun E h => by
    obtain ⟨h₁, h₂⟩ := (definedWithPowers_excludedExpressionsNonzero I P E _ _).1 h
    have h₂ := h₂ _ (List.mem_singleton_self _)
    rw [hC] at h₂
    refine ⟨S.isOpenMapAt_of_cofactor_ne_zero h₂.2, ?_⟩
    rw [evalWithPowers_excludedExpressionsNonzero]
    exact hG _ _ h₁) hκ

end Steps

/-! ### Where the derivative is 0, the function is not -/

theorem TrigAndExpLaws.sin_ne_zero_of_cos_eq_zero (A : TrigAndExpLaws I) (u : 𝕜) (h : I.cos u = 0) : I.sin u ≠ 0 :=
  fun h' => by simpa [h, h'] using A.sq u

theorem TrigAndExpLaws.cos_ne_zero_of_sin_eq_zero (A : TrigAndExpLaws I) (u : 𝕜) (h : I.sin u = 0) : I.cos u ≠ 0 :=
  fun h' => by simpa [h, h'] using A.sq u

theorem TrigAndExpLaws.cosh_ne_zero_of_sinh_eq_zero (A : TrigAndExpLaws I) (u : 𝕜) (h : I.fn .sinh u = 0) :
    I.fn .cosh u ≠ 0 := fun h' => by simpa [h, h'] using A.hsq u

end OSR.FractionalPower
