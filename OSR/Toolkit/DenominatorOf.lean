module

public import OSR.Toolkit.GeneralRoot
import OSR.Toolkit.RootLeaves

@[expose] public section

/-!
# Substitutions with the denominator of an expression

`y = x ^ (1/k)` with the denominator `k` of `2 n`, and `y = F ^ (e (c + d x) / k)`.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

/-- `2 n` -/
abbrev twoTimesN : Expr := .app2 .mul (.int 2) (.var "n")

section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {A B env : String → 𝕜} {q : ℚ} {y v s : 𝕜} {b e g h : Expr}

/-- `x ^ n = y ^ (k n)` -/
theorem EqualValues.pow_of_denominator_root_substitution (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) (hq : B "n" * 2 = q)
    (hn : B "n" = A "n") (hr : P.powDefined (A "x") (q.den : 𝕜)⁻¹)
    (hy : B "x" = P.pow (A "x") (q.den : 𝕜)⁻¹) :
    EqualValues I P A B (.pow (.var "x") (.var "n"))
      (.pow (.var "x") (.app2 .mul (denominatorHeadExpression twoTimesN) (.var "n"))) := by
  intro h
  have hd := h.2.2.resolve_left (by simp [Expr.closed])
  simp only [evalWithPowers_var] at hd
  obtain ⟨d, e⟩ := L _ _ q.den q.den_ne_zero hr hd
  obtain ⟨d', e'⟩ := D.denominator_eval (P := P) (A := B) (e := twoTimesN) ⟨trivial, trivial⟩ (q := q) (by
    simp only [twoTimesN, evalWithPowers_mul, evalWithPowers_int, evalWithPowers_var]
    rw [← hq]
    push_cast
    ring)
  rw [← hy, ← hn] at d e
  refine ⟨⟨trivial, ⟨d', trivial⟩, .inr ?_⟩, ?_⟩
  · simpa only [evalWithPowers_mul, evalWithPowers_var, e'] using d
  · change P.pow _ _ = P.pow _ _
    simpa only [evalWithPowers_mul, evalWithPowers_var, e', hn] using e

/-- `y ^ (k - 1)`, or `y ^ (k (m + 1) - 1)` where `s = k m`. -/
theorem evalWithPowers_pow_shifted_exponent (K : PowerDerivativeLaws I P) (hy : A "x" = y) (h₀ : y ≠ 0) (hd : DefinedWithPowers I P A e)
    {k : ℕ} (he : evalWithPowers I P A e = s + (k : 𝕜) - 1) (hs : P.powDefined y s) :
    DefinedWithPowers I P A (.pow (.var "x") e) ∧
      evalWithPowers I P A (.pow (.var "x") e) = P.pow y s * (y ^ k * y⁻¹) := by
  have h : evalWithPowers I P A e = s + ((k - 1 : ℤ) : 𝕜) := by
    rw [he]
    push_cast
    ring
  refine ⟨⟨trivial, hd, .inr ?_⟩, ?_⟩
  · rw [h, evalWithPowers_var, hy]
    exact K.shift_defined _ _ _ hs
  · rw [show evalWithPowers I P A (.pow (.var "x") e) = P.pow _ _ from rfl, h, evalWithPowers_var, hy,
      K.pow_add_int _ _ _ h₀, zpow_sub_one₀ h₀, zpow_natCast]

end

/-- The rules with the root of `x` whose index is the denominator of `2 n`. -/
theorem substitutionHoldsForAllExponents_root_of_denominator_two_mul_n {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    {cs : List Condition} {F H : Expr} (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P)
    (D : DenominatorHeadHasItsMeaning I) (hx : (Expr.pow (.var "x") (.var "n")).occurs F = true)
    (hq : ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → ∃ q : ℚ, evalWithPowers I P env twoTimesN = q)
    (h : ∀ env : String → 𝕜, ∀ v y k : 𝕜, ∀ j : ℕ, k = j → y ≠ 0 →
      (∀ B : Expr, B = twoTimesN → DefinedWithPowers I P (Function.update env "x" y) (denominatorHeadExpression B) ∧
        evalWithPowers I P (Function.update env "x" y) (denominatorHeadExpression B) = k) →
      (∀ m, m ≠ "x" → P.powDefined v (env m) → P.powDefined y (k * env m) ∧
        P.pow y (k * env m) = P.pow v (env m)) →
      EqualValues I P (Function.update env "x" v) (Function.update env "x" y)
        (.pow (.var "x") (.var "n")) (.pow (.var "x") (.app2 .mul (denominatorHeadExpression twoTimesN) (.var "n"))) →
      EqualValuesUpToFactor I P (y * (y ^ j)⁻¹) (Function.update env "x" v) (Function.update env "x" y) F H) :
    SubstitutionHoldsForAllExponents I P "x" cs F (.app2 .mul (denominatorHeadExpression twoTimesN) (.var "I1")) [("I1", H)]
      [("I1", .pow (.var "x") (.app2 .mul (.int 1) (.pow (denominatorHeadExpression twoTimesN) (.int (-1)))))] := by
  refine substitutionHoldsForAllExponents_root_of_const_factor K A D (by decide) fun env hc => ?_
  obtain ⟨q, hq⟩ := hq env hc
  have hq' : env "n" * 2 = q := by
    rw [← hq]
    simp only [twoTimesN, evalWithPowers_mul, evalWithPowers_int, evalWithPowers_var]
    push_cast
    ring
  have hE : ∀ E : String → 𝕜, E "n" = env "n" → evalWithPowers I P E twoTimesN = q := fun E hE => by
    simp only [twoTimesN, evalWithPowers_mul, evalWithPowers_int, evalWithPowers_var, hE, ← hq']
    push_cast
    ring
  have hk : (q.den : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
  refine ⟨q, q.den, fun v => ⟨⟨trivial, trivial⟩, hE _ (Function.update_of_ne (by decide) _ _)⟩,
    fun E h => D.denominator_eval ⟨trivial, trivial⟩ (hE E (h "n" (by decide) (by decide))),
    fun v u hu hF => ?_⟩
  obtain rfl : v = u := by simpa [evalWithPowers] using hu
  have hn : P.powDefined v (env "n") := by
    simpa [Expr.closed, evalWithPowers] using ((definedWithPowers_of_occurs rfl F hx).1 hF).2.2
  refine ⟨trivial, ?_, 1, (hasStrictDerivAt_id v).congr_of_eventuallyEq
    (.of_forall fun w => by simp [evalWithPowers]), one_ne_zero, fun y hy hyu _ hr hy' => ?_⟩
  · have := (A.mul_int v _ 2 hn).1
    rwa [Int.cast_ofNat, hq'] at this
  obtain ⟨dH, eF⟩ := h env v y q.den q.den rfl hy
    (fun B hB => hB ▸ D.denominator_eval ⟨trivial, trivial⟩ (hE _ (Function.update_of_ne (by decide) _ _)))
    (fun m _ hm => by rw [hy']; exact L v (env m) q.den q.den_ne_zero hr hm)
    (.pow_of_denominator_root_substitution L D (by rwa [Function.update_of_ne (by decide)])
      (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)])
      (by rwa [Function.update_self]) (by rwa [Function.update_self, Function.update_self])) hF
  refine ⟨dH, ?_⟩
  rw [eF, hyu]
  field_simp

end OSR.FractionalPower
