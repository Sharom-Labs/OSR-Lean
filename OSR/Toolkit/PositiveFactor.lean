module

public import OSR.Toolkit.MonomialCarry

@[expose] public section

/-!
# A constant factor inside a power

`(d u) ^ p = d ^ p u ^ p` holds for every `u` if `p` is an integer or `d > 0`, and in no other case.
A rule that substitutes `y = T(φ) / d` and writes `d ^ m y ^ m` for `T(φ) ^ m` needs this condition.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} {x m N₀ : String} {e δe : Expr}
  {env A B : String → 𝕜} {N : MonomialBases 𝕜} {t δ u v q : 𝕜}

variable (I P) in
/-- Powers of a positive base, and powers with a positive factor in the base. -/
structure PositiveFactor : Prop where
  defined : ∀ d q, I.lt 0 d → P.powDefined d q
  cancel : ∀ d u q, I.lt 0 d → P.powDefined (d * u) q → P.powDefined u q

theorem PositiveFactor.realWithHeads (E : HeadInterpretation ℝ) :
    PositiveFactor (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) where
  defined _ _ h := .inl h
  cancel _ _ _ hd h := by
    rcases h with h | ⟨h, hk⟩
    · exact .inl ((mul_pos_iff_of_pos_left hd).1 h)
    · exact .inr ⟨right_ne_zero_of_mul h, hk⟩

theorem exists_real_of_pos {d : ℂ} (h : FieldInterpretation.complex.lt 0 d) : ∃ r : ℝ, 0 < r ∧ d = r := by
  obtain ⟨-, h₁, h₂⟩ := h
  exact ⟨d.re, by simpa using h₂, Complex.ext (by simp) (by simpa using h₁)⟩

theorem PositiveFactor.complexWithHeads (E : HeadInterpretation ℂ) :
    PositiveFactor (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) where
  defined _ _ h := by
    obtain ⟨r, hr, rfl⟩ := exists_real_of_pos h
    exact .inl (Complex.ofReal_mem_slitPlane.2 hr)
  cancel d u q hd h := by
    obtain ⟨r, hr, rfl⟩ := exists_real_of_pos hd
    rcases h with h | ⟨h, hk⟩
    · refine .inl ?_
      rw [Complex.mem_slitPlane_iff] at h ⊢
      simpa [hr, hr.ne'] using h
    · exact .inr ⟨right_ne_zero_of_mul h, hk⟩

/-- The condition of these rules: `m` is an integer or `d > 0`. -/
theorem int_or_pos_of_conditionHolds (h : ConditionHoldsWithPowers I P env (.or (.int (.var m)) (.gt e (.int 0)))) :
    (∃ k : ℤ, env m = k) ∨ I.lt 0 (evalWithPowers I P env e) :=
  h.imp (fun h => h.2.imp fun _ => (I.toInt?_eq _ _).1) fun h => by
    have := h.2.2
    rwa [show evalWithPowers I P env (.int 0) = 0 from Int.cast_zero] at this

namespace PositiveFactor

variable (Z : PositiveFactor I P) (K : PowerDerivativeLaws I P) (G : PowerAlgebraLaws I P)
include Z K

theorem powDefined_of_int_or_pos (hc : (∃ k : ℤ, q = k) ∨ I.lt 0 v) (h0 : v ≠ 0) : P.powDefined v q := by
  rcases hc with ⟨k, rfl⟩ | h
  · exact K.int_defined _ _ h0
  · exact Z.defined _ _ h

include G

theorem pow_ne (hc : (∃ k : ℤ, q = k) ∨ I.lt 0 v) (h0 : v ≠ 0) : P.pow v q ≠ 0 :=
  G.ne_zero _ _ (Z.powDefined_of_int_or_pos K hc h0)

theorem pow_mul_of_int_or_pos (hc : (∃ k : ℤ, q = k) ∨ I.lt 0 v) (h : P.powDefined (v * u) q) :
    P.powDefined u q ∧ P.pow (v * u) q = P.pow v q * P.pow u q := by
  have hu : P.powDefined u q := by
    rcases hc with ⟨k, rfl⟩ | hv
    · exact K.int_defined _ _ (right_ne_zero_of_mul (K.ne_zero _ _ h))
    · exact Z.cancel _ _ _ hv h
  exact ⟨hu, (G.mul_base _ _ _ hc h hu).2⟩

/-- `T(φ) ^ m` against `y ^ m`, where `d y = T(φ)`. -/
theorem mono (hc : (∃ k : ℤ, A m = k) ∨ I.lt 0 δ) (S : SubstitutedVariableValue I P A B x δe δ t)
    (hT : evalWithPowers I P A e = t) (hx : m ≠ x) (hN : N.b = P.pow δ (A m)) :
    MonomialQuotientValue I P A B N 0 1 0 0 (.pow e (.var m)) (.pow (.var x) (.var m)) := fun hd => by
  have hp : P.powDefined (δ * B x) (A m) := by
    obtain ⟨-, -, h | h⟩ := hd
    · exact absurd h.1 (by simp [Expr.closed])
    · rwa [hT, ← S.y] at h
  obtain ⟨h₁, h₂⟩ := Z.pow_mul_of_int_or_pos K G hc hp
  have hB : B m = A m := S.off m hx
  refine ⟨⟨trivial, trivial, .inr ?_⟩, ?_⟩
  · rw [show evalWithPowers I P B (.var m) = B m from rfl, hB]
    exact h₁
  · rw [show evalWithPowers I P A (.pow e (.var m)) = P.pow (evalWithPowers I P A e) (A m) from rfl, hT, ← S.y, h₂,
      show evalWithPowers I P B (.pow (.var x) (.var m)) = P.pow (B x) (B m) from rfl, hB]
    simp [MonomialBases.monomial, hN, mul_comm]

omit G in
/-- The constant `d ^ (m + 1)`. -/
theorem constantValue_pow_succ (hc : (∃ k : ℤ, env m = k) ∨ I.lt 0 δ) (h0 : δ ≠ 0)
    (s : ConstantValue I P env x N₀ δe δ) (h₁ : m ≠ x) (h₂ : m ≠ N₀) :
    ConstantValue I P env x N₀ (.pow δe (.app2 .add (.var m) (.int 1))) (P.pow δ (env m) * δ) :=
  fun E hE => by
  have e : evalWithPowers I P E (.app2 .add (.var m) (.int 1)) = env m + (1 : ℤ) := by
    simp only [evalWithPowers, hE m h₁ h₂]
  refine ⟨⟨(s E hE).1, ⟨trivial, trivial⟩, .inr ?_⟩, ?_⟩
  · rw [(s E hE).2, e]
    exact K.shift_defined _ _ _ (Z.powDefined_of_int_or_pos K hc h0)
  · rw [show evalWithPowers I P E (.pow δe (.app2 .add (.var m) (.int 1))) =
      P.pow (evalWithPowers I P E δe) (evalWithPowers I P E (.app2 .add (.var m) (.int 1))) from rfl, (s E hE).2, e,
      K.pow_add_int _ _ _ h0, zpow_one]

end PositiveFactor

/-- A sum of three terms, written backwards. -/
theorem MonomialQuotientValue.add_swap {e₁ e₂ e₃ h₁ h₂ h₃ : Expr} {p q i j p₂ q₂ i₂ j₂ p₃ q₃ i₃ j₃ : ℤ}
    (a₁ : MonomialQuotientValue I P A B N p q i j e₁ h₁) (a₂ : MonomialQuotientValue I P A B N p₂ q₂ i₂ j₂ e₂ h₂)
    (a₃ : MonomialQuotientValue I P A B N p₃ q₃ i₃ j₃ e₃ h₃)
    (hp : p₂ = p) (hq : q₂ = q) (hi : i₂ = i) (hj : j₂ = j)
    (hp' : p₃ = p) (hq' : q₃ = q) (hi' : i₃ = i) (hj' : j₃ = j) :
    MonomialQuotientValue I P A B N p q i j (.app2 .add (.app2 .add e₁ e₂) e₃)
      (.app2 .add (.app2 .add h₃ h₂) h₁) := fun hd => by
  obtain ⟨d, e⟩ := (a₁.add a₂ hp hq hi hj).add a₃ hp' hq' hi' hj' hd
  exact ⟨⟨⟨d.2, d.1.2⟩, d.1.1⟩, by rw [e]; simp only [evalWithPowers]; ring⟩

end OSR.FractionalPower
